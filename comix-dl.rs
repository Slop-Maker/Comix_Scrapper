use anyhow::{anyhow, bail, Context, Result};
use clap::Parser;
use reqwest::blocking::Client;
use reqwest::dns::{Addrs, Name, Resolve, Resolving};
use reqwest::header::{HeaderMap, HeaderValue, ACCEPT, CONTENT_TYPE, COOKIE, RETRY_AFTER};
use scraper::{ElementRef, Html, Selector};
use std::collections::HashSet;
use std::fs;
use std::io::{BufWriter, Read, Write};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, ToSocketAddrs};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::Duration;
use url::{Host, Url};

const DEFAULT_USER_AGENT: &str =
    "Mozilla/5.0 (X11; Linux x86_64; rv:128.0) Gecko/20100101 Firefox/128.0";
const MAX_HTML_SIZE_BYTES: u64 = 15 * 1024 * 1024; // 15 MiB
const MAX_ERROR_SIZE_BYTES: u64 = 256 * 1024; // 256 KiB
const MAX_COOKIE_SIZE_BYTES: u64 = 64 * 1024; // 64 KiB
const MAX_RETRY_AFTER_SECS: u64 = 60;
const DNS_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_INFLIGHT_DNS_LOOKUPS: usize = 16;
const MAX_IMAGE_DIMENSION: u32 = 10_000;
const MAX_IMAGE_PIXELS: u64 = 50_000_000;
const MAX_IMAGE_DECODE_ALLOC_BYTES: u64 = 256 * 1024 * 1024; // 256 MiB
const MAX_ALLOWED_IMAGE_MIB: u64 = 512;
const MAX_ALLOWED_DELAY_MS: u64 = 300_000;

static ACTIVE_DNS_LOOKUPS: AtomicUsize = AtomicUsize::new(0);

#[derive(Parser)]
#[command(
    name = "comix-dl",
    version,
    about = "Secure CLI tool for downloading manga/comics."
)]
struct Args {
    series_url: String,
    #[arg(short, long, default_value = "downloads")]
    output: PathBuf,
    #[arg(long)]
    chapter_selector: Option<String>,
    #[arg(long)]
    image_selector: Option<String>,
    #[arg(long)]
    next_selector: Option<String>,
    #[arg(long)]
    title_selector: Option<String>,
    #[arg(long)]
    image_attr: Option<String>,
    #[arg(long)]
    chapter_query: Option<String>,
    #[arg(long, default_value_t = 1000u64)]
    delay_ms: u64,
    #[arg(long, default_value_t = 20u64)]
    max_image_mib: u64,
    #[arg(long, default_value_t = 100usize)]
    max_chapters: usize,
    #[arg(long, default_value_t = 100usize)]
    max_pages_per_chapter: usize,
    #[arg(long, default_value_t = 500usize)]
    max_images_per_chapter: usize,
    #[arg(long, default_value_t = 5000u64)]
    max_total_data_mib: u64, // 5 GiB default
    #[arg(long)]
    force: bool,
    #[arg(long)]
    reverse_chapters: bool,
    #[arg(long)]
    follow_next: bool,
    #[arg(long)]
    allow_external: bool,
    #[arg(long)]
    cookie_file: Option<PathBuf>,
    #[arg(long)]
    user_agent: Option<String>,
}

struct DownloadStats {
    total_bytes: u64,
}

impl DownloadStats {
    fn add_and_check(&mut self, bytes: u64, max_total_bytes: u64) -> Result<()> {
        self.total_bytes = self.total_bytes.saturating_add(bytes);
        if self.total_bytes > max_total_bytes {
            bail!(
                "Exceeded --max-total-data-mib ({} MiB)",
                max_total_bytes / 1024 / 1024
            );
        }
        Ok(())
    }
}

#[derive(Debug)]
struct ChapterLink {
    url: Url,
    name: String,
}

struct DnsPermit;

impl DnsPermit {
    fn try_acquire() -> Option<Self> {
        let mut current = ACTIVE_DNS_LOOKUPS.load(Ordering::Relaxed);
        loop {
            if current >= MAX_INFLIGHT_DNS_LOOKUPS {
                return None;
            }
            match ACTIVE_DNS_LOOKUPS.compare_exchange_weak(
                current,
                current + 1,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Some(DnsPermit),
                Err(actual) => current = actual,
            }
        }
    }
}

impl Drop for DnsPermit {
    fn drop(&mut self) {
        ACTIVE_DNS_LOOKUPS.fetch_sub(1, Ordering::AcqRel);
    }
}

// --- SSRF Protection: Custom DNS Resolver with Bounded Threads, Timeout & IP Filtering ---
struct SafeResolver;

impl Resolve for SafeResolver {
    fn resolve(&self, name: Name) -> Resolving {
        let host = name.as_str().to_string();
        Box::pin(async move {
            let permit = DnsPermit::try_acquire().ok_or_else(|| {
                Box::new(std::io::Error::new(
                    std::io::ErrorKind::WouldBlock,
                    "Too many concurrent/stalled DNS lookups",
                )) as Box<dyn std::error::Error + Send + Sync>
            })?;

            let (tx, rx) = mpsc::channel();
            thread::spawn(move || {
                let _guard = permit;
                let res = (host.as_str(), 0)
                    .to_socket_addrs()
                    .map(|iter| iter.collect::<Vec<SocketAddr>>());
                let _ = tx.send(res);
            });

            let resolved = rx
                .recv_timeout(DNS_TIMEOUT)
                .map_err(|_| {
                    Box::new(std::io::Error::new(
                        std::io::ErrorKind::TimedOut,
                        "DNS resolution timed out",
                    )) as Box<dyn std::error::Error + Send + Sync>
                })?
                .map_err(|e| Box::new(e) as Box<dyn std::error::Error + Send + Sync>)?;

            let addrs: Vec<SocketAddr> = resolved
                .into_iter()
                .filter(|addr| !is_private_ip(&addr.ip()))
                .collect();

            if addrs.is_empty() {
                return Err(Box::new(std::io::Error::new(
                    std::io::ErrorKind::AddrNotAvailable,
                    "No public IP addresses found for host (SSRF blocked)",
                ))
                    as Box<dyn std::error::Error + Send + Sync>);
            }
            let addrs: Addrs = Box::new(addrs.into_iter());
            Ok(addrs)
        })
    }
}

fn is_private_ipv4(ipv4: &Ipv4Addr) -> bool {
    let [a, b, c, _] = ipv4.octets();
    ipv4.is_loopback()
        || ipv4.is_private()
        || ipv4.is_link_local()
        || ipv4.is_unspecified()
        || ipv4.is_broadcast()
        || ipv4.is_documentation()
        || ipv4.is_multicast()
        || a == 0 // 0.0.0.0/8
        || (a == 100 && (b & 0xC0) == 64) // 100.64.0.0/10 (CGNAT)
        || (a == 192 && b == 0 && c == 0) // 192.0.0.0/24
        || (a == 192 && b == 88 && c == 99) // 192.88.99.0/24
        || (a == 198 && (b == 18 || b == 19)) // 198.18.0.0/15
        || a >= 240 // 240.0.0.0/4
}

fn ipv4_from_segments(hi: u16, lo: u16) -> Ipv4Addr {
    Ipv4Addr::new((hi >> 8) as u8, hi as u8, (lo >> 8) as u8, lo as u8)
}

fn is_private_ip(ip: &IpAddr) -> bool {
    match ip {
        IpAddr::V4(ipv4) => is_private_ipv4(ipv4),
        IpAddr::V6(ipv6) => {
            if ipv6.is_loopback() || ipv6.is_unspecified() || ipv6.is_multicast() {
                return true;
            }
            let seg = ipv6.segments();

            // Link-local (fe80::/10) & Unique local (fc00::/7)
            if (seg[0] & 0xffc0) == 0xfe80 || (seg[0] & 0xfe00) == 0xfc00 {
                return true;
            }
            // Documentation (2001:db8::/32) & Discard-only (100::/64)
            if (seg[0] == 0x2001 && seg[1] == 0x0db8)
                || (seg[0] == 0x0100 && seg[1] == 0 && seg[2] == 0 && seg[3] == 0)
            {
                return true;
            }
            // IPv4-mapped IPv6 (::ffff:0:0/96) & IPv4-compatible IPv6 (::/96)
            if seg[0] == 0 && seg[1] == 0 && seg[2] == 0 && seg[3] == 0 && seg[4] == 0 {
                if seg[5] == 0xffff || seg[5] == 0 {
                    return is_private_ipv4(&ipv4_from_segments(seg[6], seg[7]));
                }
            }
            // NAT64 well-known (64:ff9b::/96) & local-use (64:ff9b:1::/48)
            if seg[0] == 0x0064 && seg[1] == 0xff9b {
                if seg[2] == 1 {
                    return true;
                }
                if seg[2] == 0 && seg[3] == 0 && seg[4] == 0 && seg[5] == 0 {
                    return is_private_ipv4(&ipv4_from_segments(seg[6], seg[7]));
                }
            }
            // 6to4 (2002::/16)
            if seg[0] == 0x2002 {
                return is_private_ipv4(&ipv4_from_segments(seg[1], seg[2]));
            }
            // Teredo (2001:0000::/32)
            if seg[0] == 0x2001 && seg[1] == 0x0000 {
                return true;
            }

            false
        }
    }
}

/// Validates HTTPS scheme, absence of embedded credentials, allowed port, literal IPs,
/// local domain suffixes, and external-host policy.
fn validate_target_url(
    url: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
) -> Result<()> {
    if url.scheme() != "https" {
        bail!("URL must use HTTPS");
    }
    if !url.username().is_empty() || url.password().is_some() {
        bail!("URL must not contain embedded credentials");
    }

    let port = url.port_or_known_default().unwrap_or(443);
    if port != 443 && port != allowed_port {
        bail!("refusing connection to non-standard port {port}");
    }
    if !allow_external && port != allowed_port {
        bail!("refusing connection to unexpected port {port}");
    }

    let host = url.host().context("URL has no host")?;
    match host {
        Host::Ipv4(ipv4) => {
            if is_private_ip(&IpAddr::V4(ipv4)) {
                bail!("refusing connection to private/reserved IPv4 literal");
            }
        }
        Host::Ipv6(ipv6) => {
            if is_private_ip(&IpAddr::V6(ipv6)) {
                bail!("refusing connection to private/reserved IPv6 literal");
            }
        }
        Host::Domain(domain) => {
            let trimmed = domain.trim_start_matches('[').trim_end_matches(']');
            if let Ok(ip) = trimmed.parse::<IpAddr>() {
                if is_private_ip(&ip) {
                    bail!("refusing connection to private/reserved IP literal");
                }
            }
            let lower = domain.to_ascii_lowercase();
            if lower == "localhost"
                || lower.ends_with(".localhost")
                || lower.ends_with(".local")
                || lower.ends_with(".internal")
            {
                bail!("refusing connection to local hostname");
            }
        }
    }

    let host_str = url.host_str().context("URL has no host")?;
    if !allow_external && !host_allowed(host_str, allowed_host) {
        bail!("refusing external host '{host_str}'");
    }

    Ok(())
}

fn origin_referer(url: &Url) -> Option<String> {
    let host = url.host_str()?;
    match url.port() {
        Some(port) => Some(format!("https://{host}:{port}/")),
        None => Some(format!("https://{host}/")),
    }
}

fn main() {
    if let Err(error) = run() {
        eprintln!("Error: {}", sanitize_for_terminal(&format!("{error:#}")));
        std::process::exit(1);
    }
}

fn run() -> Result<()> {
    let args = Args::parse();
    if args.max_image_mib == 0 || args.max_image_mib > MAX_ALLOWED_IMAGE_MIB {
        bail!("--max-image-mib must be between 1 and {MAX_ALLOWED_IMAGE_MIB}");
    }
    if args.max_total_data_mib == 0 {
        bail!("--max-total-data-mib must be > 0");
    }
    if args.max_chapters == 0 {
        bail!("--max-chapters must be > 0");
    }
    if args.delay_ms > MAX_ALLOWED_DELAY_MS {
        bail!("--delay-ms must be <= {MAX_ALLOWED_DELAY_MS}");
    }

    let series_url = Url::parse(&args.series_url).context("parsing series URL")?;
    let allowed_host = series_url
        .host_str()
        .context("series URL has no host")?
        .to_string();
    let allowed_port = series_url.port_or_known_default().unwrap_or(443);
    validate_target_url(&series_url, &allowed_host, allowed_port, true)?;

    // Fail fast on malformed --chapter-query before hitting network/disk
    if let Some(extra_query) = &args.chapter_query {
        let mut probe = series_url.clone();
        append_query(&mut probe, extra_query)?;
    }

    // Filesystem Security: reject symlinked --output target, then canonicalize root
    is_safe_path(&args.output)?;
    fs::create_dir_all(&args.output).context("creating base output dir")?;
    let base_output = fs::canonicalize(&args.output).context("canonicalizing base output")?;

    let user_agent = args.user_agent.as_deref().unwrap_or(DEFAULT_USER_AGENT);

    // Cookie Security: load, trim, and validate HTTP Cookie header upfront
    let cookie_value = if let Some(file) = &args.cookie_file {
        read_cookie_file(file)?
    } else {
        let env_cookie = std::env::var("COMIX_COOKIE").unwrap_or_default();
        validate_cookie_value(&env_cookie, "COMIX_COOKIE")?
    };

    let client = build_client(user_agent, &allowed_host, allowed_port, args.allow_external)?;
    let max_total_bytes = args.max_total_data_mib.saturating_mul(1024 * 1024);
    let mut stats = DownloadStats { total_bytes: 0 };

    let series_html = fetch_html(
        &client,
        &series_url,
        &allowed_host,
        allowed_port,
        args.allow_external,
        None,
        &cookie_value,
        &mut stats,
        max_total_bytes,
    )?;
    let series_document = Html::parse_document(&series_html);

    let series_title = extract_title(&series_document, &series_url, &args)?;
    let series_dir_name = sanitize_component(&series_title, &allowed_host);
    let series_dir = base_output.join(&series_dir_name);

    is_safe_child_path(&base_output, &series_dir)?;
    fs::create_dir_all(&series_dir).context("creating series directory")?;
    let series_dir = fs::canonicalize(&series_dir).context("canonicalizing series dir")?;

    if !series_dir.starts_with(&base_output) {
        bail!("Path traversal detected: series directory escaped base output");
    }

    println!("Series: {}", sanitize_for_terminal(&series_title));
    println!(
        "Output: {}",
        sanitize_for_terminal(&series_dir.display().to_string())
    );

    let chapters = collect_chapter_links(
        &series_document,
        &series_url,
        &allowed_host,
        allowed_port,
        &args,
    )?;
    println!("Found {} chapter links.", chapters.len());

    let mut used_names = HashSet::new();
    let mut failed = 0usize;

    for (index, chapter) in chapters.iter().enumerate() {
        let chapter_name = chapter_dir_name(index + 1, chapter);
        let unique_name = unique_name(chapter_name, &mut used_names);
        let chapter_dir = series_dir.join(&unique_name);

        is_safe_child_path(&series_dir, &chapter_dir)?;
        fs::create_dir_all(&chapter_dir).context("creating chapter directory")?;
        let chapter_dir = fs::canonicalize(&chapter_dir).context("canonicalizing chapter dir")?;

        if !chapter_dir.starts_with(&series_dir) {
            bail!("Path traversal detected: chapter directory escaped series directory");
        }

        let complete_marker = chapter_dir.join(".complete");
        is_safe_child_path(&chapter_dir, &complete_marker)?;

        if !args.force && complete_marker.exists() {
            if marker_matches_url(&complete_marker, chapter.url.as_str()) {
                println!(
                    "Skipping completed: {}",
                    sanitize_for_terminal(&unique_name)
                );
                continue;
            } else {
                eprintln!(
                    "Warning: .complete URL mismatch in {}; re-downloading.",
                    sanitize_for_terminal(&unique_name)
                );
            }
        }

        println!(
            "Downloading chapter {}: {}",
            index + 1,
            sanitize_for_terminal(chapter.url.as_str())
        );

        match download_chapter(
            &client,
            chapter,
            &chapter_dir,
            &allowed_host,
            allowed_port,
            &series_url,
            &args,
            &mut stats,
            max_total_bytes,
            &cookie_value,
        ) {
            Ok(pages) => {
                if let Err(err) = write_atomic(&complete_marker, chapter.url.as_str().as_bytes()) {
                    eprintln!(
                        "Warning: could not write completion marker for {}: {}",
                        sanitize_for_terminal(&chapter.name),
                        sanitize_for_terminal(&err.to_string())
                    );
                }
                println!(
                    "Processed {pages} pages -> {}",
                    sanitize_for_terminal(&chapter_dir.display().to_string())
                );
            }
            Err(error) => {
                eprintln!(
                    "Error downloading chapter {}: {}",
                    sanitize_for_terminal(&unique_name),
                    sanitize_for_terminal(&format!("{error:#}"))
                );
                failed += 1;
            }
        }
        throttle(args.delay_ms);
    }

    if failed > 0 {
        bail!("{failed} chapter(s) failed");
    }
    println!(
        "Done. Total downloaded: {} MiB",
        stats.total_bytes / 1024 / 1024
    );
    Ok(())
}

fn build_client(
    user_agent: &str,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
) -> Result<Client> {
    let mut headers = HeaderMap::new();
    headers.insert(
        ACCEPT,
        HeaderValue::from_static(
            "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        ),
    );

    let allowed_host_owned = allowed_host.to_string();
    let redirect_policy = reqwest::redirect::Policy::custom(move |attempt| {
        if attempt.previous().len() >= 5 {
            return attempt.error("too many redirects");
        }
        if let Err(err) = validate_target_url(
            attempt.url(),
            &allowed_host_owned,
            allowed_port,
            allow_external,
        ) {
            return attempt.error(format!("blocked redirect: {err}"));
        }
        attempt.follow()
    });

    Client::builder()
        .user_agent(user_agent)
        .default_headers(headers)
        .no_proxy() // Prevent HTTP_PROXY/HTTPS_PROXY from bypassing SafeResolver
        .dns_resolver(Arc::new(SafeResolver))
        .timeout(Duration::from_secs(90))
        .connect_timeout(Duration::from_secs(20))
        .redirect(redirect_policy)
        .build()
        .context("building HTTP client")
}

fn validate_cookie_value(raw: &str, source_label: &str) -> Result<String> {
    let trimmed = raw.trim().to_string();
    if trimmed.is_empty() {
        return Ok(trimmed);
    }
    if !trimmed.contains('=') {
        bail!("{source_label} does not look like a valid HTTP Cookie header (missing '=')");
    }
    HeaderValue::from_str(&trimmed)
        .with_context(|| format!("{source_label} contains invalid HTTP header bytes"))?;
    Ok(trimmed)
}

fn read_cookie_file(path: &Path) -> Result<String> {
    const FORBIDDEN_EXACT_NAMES: &[&str] = &[
        "id_rsa",
        "id_ed25519",
        "id_ecdsa",
        "id_dsa",
        ".netrc",
        ".npmrc",
        ".pypirc",
        ".git-credentials",
        ".env",
        "shadow",
        "passwd",
        "authorized_keys",
    ];
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase();
    if FORBIDDEN_EXACT_NAMES.iter().any(|bad| file_name == *bad) {
        bail!(
            "Refusing to load --cookie-file from a sensitive-looking filename: {}",
            path.display()
        );
    }

    is_safe_path(path)?;
    let metadata = fs::symlink_metadata(path).context("reading cookie file metadata")?;
    if !metadata.file_type().is_file() {
        bail!("Cookie path {} is not a regular file", path.display());
    }
    if metadata.len() > MAX_COOKIE_SIZE_BYTES {
        bail!(
            "Cookie file {} exceeds {} KiB limit",
            path.display(),
            MAX_COOKIE_SIZE_BYTES / 1024
        );
    }

    #[cfg(unix)]
    {
        let mode = metadata.permissions().mode();
        if mode & 0o077 != 0 {
            bail!(
                "Cookie file {} has insecure permissions (readable/writable by group/others). Run: chmod 600 {}",
                path.display(),
                path.display()
            );
        }
    }

    let file = fs::File::open(path).context("opening cookie file")?;
    let mut contents = String::new();
    let read = file
        .take(MAX_COOKIE_SIZE_BYTES + 1)
        .read_to_string(&mut contents)
        .context("reading cookie file")?;
    if read as u64 > MAX_COOKIE_SIZE_BYTES {
        bail!("Cookie file {} exceeds size limit", path.display());
    }

    validate_cookie_value(&contents, "cookie file")
}

/// Checks that the path itself is not a symlink (safe for user-supplied root paths even on OSes
/// where `/var` or `/tmp` are system symlinks).
fn is_safe_path(path: &Path) -> Result<()> {
    if let Ok(metadata) = fs::symlink_metadata(path) {
        if metadata.file_type().is_symlink() {
            bail!("Security: Path is a symbolic link: {}", path.display());
        }
    }
    Ok(())
}

/// Checks that `target` lies strictly underneath `base` (no `..`, no prefix escape) and that no
/// component inside `base` up to `target` is a symlink.
fn is_safe_child_path(base: &Path, target: &Path) -> Result<()> {
    let rel = target.strip_prefix(base).map_err(|_| {
        anyhow!(
            "Path traversal detected: {} escapes {}",
            target.display(),
            base.display()
        )
    })?;

    let mut cursor = base.to_path_buf();
    for component in rel.components() {
        match component {
            Component::Normal(part) => {
                cursor.push(part);
                if let Ok(meta) = fs::symlink_metadata(&cursor) {
                    if meta.file_type().is_symlink() {
                        bail!("Security: Path is a symbolic link: {}", cursor.display());
                    }
                }
            }
            _ => bail!("Security: Disallowed path component in {}", target.display()),
        }
    }
    Ok(())
}

fn marker_matches_url(marker_path: &Path, expected_url: &str) -> bool {
    if is_safe_path(marker_path).is_err() {
        return false;
    }
    let Ok(file) = fs::File::open(marker_path) else {
        return false;
    };
    let mut contents = String::new();
    if file.take(4096).read_to_string(&mut contents).is_err() {
        return false;
    }
    contents.trim() == expected_url
}

fn fetch_html(
    client: &Client,
    url: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
    referer: Option<&str>,
    cookie: &str,
    stats: &mut DownloadStats,
    max_total_bytes: u64,
) -> Result<String> {
    let response = http_get_with_retry(
        client,
        url,
        allowed_host,
        allowed_port,
        allow_external,
        referer,
        cookie,
    )?;
    let content_type = response
        .headers()
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .unwrap_or("")
        .to_lowercase();

    if !content_type.starts_with("text/html")
        && !content_type.starts_with("application/xhtml+xml")
    {
        bail!(
            "unexpected content type '{}' for HTML page",
            sanitize_for_terminal(&content_type)
        );
    }

    let mut html_bytes = Vec::new();
    let bytes_read = response
        .take(MAX_HTML_SIZE_BYTES + 1)
        .read_to_end(&mut html_bytes)
        .context("reading HTML body")?;
    if bytes_read as u64 > MAX_HTML_SIZE_BYTES {
        bail!(
            "HTML response exceeded {} MiB limit",
            MAX_HTML_SIZE_BYTES / 1024 / 1024
        );
    }
    stats.add_and_check(bytes_read as u64, max_total_bytes)?;

    String::from_utf8(html_bytes).context("HTML response was not valid UTF-8")
}

fn parse_retry_after(headers: &HeaderMap) -> u64 {
    headers
        .get(RETRY_AFTER)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.trim().parse::<u64>().ok())
        .unwrap_or(5)
        .min(MAX_RETRY_AFTER_SECS)
}

fn http_get_with_retry(
    client: &Client,
    url: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
    referer: Option<&str>,
    cookie: &str,
) -> Result<reqwest::blocking::Response> {
    validate_target_url(url, allowed_host, allowed_port, allow_external)?;

    let mut last_error = None;
    for attempt in 1..=3u32 {
        if attempt > 1 {
            thread::sleep(Duration::from_millis(1000 * attempt as u64 + 500));
        }

        let mut builder = client.get(url.clone());

        let host_str = url.host_str().unwrap_or("");
        // Send cookies ONLY to the exact series host
        if is_exact_host(host_str, allowed_host) && !cookie.is_empty() {
            builder = builder.header(COOKIE, cookie);
        }
        if host_allowed(host_str, allowed_host) {
            if let Some(referer) = referer {
                builder = builder.header(reqwest::header::REFERER, referer);
            }
        }

        match builder.send() {
            Ok(response) => {
                let status = response.status();
                if status.is_success() {
                    validate_target_url(
                        response.url(),
                        allowed_host,
                        allowed_port,
                        allow_external,
                    )?;
                    return Ok(response);
                }

                let headers = response.headers().clone();
                let retry_after = parse_retry_after(&headers);

                let mut error_body = String::new();
                let _ = response
                    .take(MAX_ERROR_SIZE_BYTES)
                    .read_to_string(&mut error_body);
                let error = anyhow!(
                    "HTTP {status} for {}: {}",
                    sanitize_for_terminal(url.as_str()),
                    truncate_for_error(&error_body, 200)
                );

                if status == 429 {
                    eprintln!("Rate limited. Waiting {retry_after}s...");
                    thread::sleep(Duration::from_secs(retry_after));
                    last_error = Some(error);
                    continue;
                }
                if matches!(status.as_u16(), 500 | 502 | 503 | 504) {
                    last_error = Some(error);
                    continue;
                }
                return Err(error);
            }
            Err(error) => {
                last_error = Some(anyhow!(
                    "request to {} failed: {}",
                    sanitize_for_terminal(url.as_str()),
                    sanitize_for_terminal(&error.to_string())
                ));
                continue;
            }
        }
    }
    Err(last_error.unwrap_or_else(|| anyhow!("request failed")))
}

fn is_exact_host(candidate: &str, allowed: &str) -> bool {
    !candidate.is_empty() && !allowed.is_empty() && candidate.eq_ignore_ascii_case(allowed)
}

fn host_allowed(candidate: &str, allowed: &str) -> bool {
    if candidate.is_empty() || allowed.is_empty() {
        return false;
    }
    let c = candidate.to_ascii_lowercase();
    let a = allowed.to_ascii_lowercase();
    if c == a {
        return true;
    }
    c.len() > a.len() && c.ends_with(&a) && c.as_bytes()[c.len() - a.len() - 1] == b'.'
}

fn download_chapter(
    client: &Client,
    chapter: &ChapterLink,
    chapter_dir: &Path,
    allowed_host: &str,
    allowed_port: u16,
    series_url: &Url,
    args: &Args,
    stats: &mut DownloadStats,
    max_total_bytes: u64,
    cookie: &str,
) -> Result<u64> {
    let mut current_url = chapter.url.clone();
    if let Some(extra_query) = &args.chapter_query {
        append_query(&mut current_url, extra_query)?;
    }

    let series_referer = origin_referer(series_url);
    let chapter_referer = origin_referer(&chapter.url);

    let mut visited = HashSet::new();
    let mut image_urls = Vec::new();
    let mut seen_images = HashSet::new();
    let mut page_count = 0usize;

    while page_count < args.max_pages_per_chapter {
        if !visited.insert(current_url.clone()) {
            break;
        }
        let html = fetch_html(
            client,
            &current_url,
            allowed_host,
            allowed_port,
            args.allow_external,
            series_referer.as_deref(),
            cookie,
            stats,
            max_total_bytes,
        )?;
        let document = Html::parse_document(&html);
        let images =
            collect_image_urls(&document, &current_url, allowed_host, allowed_port, args)?;

        for url in images {
            if seen_images.insert(url.clone()) {
                image_urls.push(url);
            }
        }

        if image_urls.len() > args.max_images_per_chapter {
            bail!(
                "Exceeded --max-images-per-chapter ({})",
                args.max_images_per_chapter
            );
        }

        page_count += 1;
        if !args.follow_next && args.next_selector.is_none() {
            break;
        }
        match find_next_url(&document, &current_url, allowed_host, allowed_port, args)? {
            Some(next_url) => current_url = next_url,
            None => break,
        }
    }

    if image_urls.is_empty() {
        bail!("no images found");
    }

    for (index, url) in image_urls.iter().enumerate() {
        let bytes = download_image(
            client,
            url,
            chapter_dir,
            index + 1,
            allowed_host,
            allowed_port,
            chapter_referer.as_deref(),
            args,
            cookie,
        )?;
        stats.add_and_check(bytes, max_total_bytes)?;
        throttle(args.delay_ms);
    }
    Ok(image_urls.len() as u64)
}

fn is_acceptable_image_content_type(content_type: &str) -> bool {
    let media_type = content_type
        .split(';')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    if media_type.is_empty() {
        return true;
    }
    if media_type == "image/svg+xml" {
        return false;
    }
    media_type.starts_with("image/")
        || media_type == "application/octet-stream"
        || media_type == "binary/octet-stream"
}

fn download_image(
    client: &Client,
    url: &Url,
    chapter_dir: &Path,
    page_index: usize,
    allowed_host: &str,
    allowed_port: u16,
    referer: Option<&str>,
    args: &Args,
    cookie: &str,
) -> Result<u64> {
    let part_path = chapter_dir.join(format!("{page_index:03}.part"));
    is_safe_child_path(chapter_dir, &part_path)?;
    if part_path.exists() {
        let _ = fs::remove_file(&part_path);
    }

    let mut response = http_get_with_retry(
        client,
        url,
        allowed_host,
        allowed_port,
        args.allow_external,
        referer,
        cookie,
    )?;

    if let Some(ct) = response
        .headers()
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
    {
        if !is_acceptable_image_content_type(ct) {
            bail!(
                "unexpected content type '{}' for image",
                sanitize_for_terminal(ct)
            );
        }
    }

    let max_bytes = args.max_image_mib.saturating_mul(1024 * 1024);

    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&part_path)
        .with_context(|| format!("creating {}", part_path.display()))?;

    let mut downloaded: u64 = 0;
    let download_result = (|| -> Result<()> {
        while let Some(chunk) = response.chunk().context("reading HTTP body")? {
            downloaded = downloaded.saturating_add(chunk.len() as u64);
            if downloaded > max_bytes {
                bail!("download exceeded limit of {max_bytes} bytes");
            }
            file.write_all(&chunk).context("writing chunk to disk")?;
        }
        file.flush()?;
        file.sync_all()?;
        Ok(())
    })();

    drop(file);
    if let Err(err) = download_result {
        let _ = fs::remove_file(&part_path);
        return Err(err);
    }

    let destination = chapter_dir.join(format!("{page_index:03}.png"));
    is_safe_child_path(chapter_dir, &destination)?;
    let tmp_png_path = chapter_dir.join(format!("{page_index:03}.png.tmp"));
    is_safe_child_path(chapter_dir, &tmp_png_path)?;
    if tmp_png_path.exists() {
        let _ = fs::remove_file(&tmp_png_path);
    }

    let encode_result = validate_and_reencode_image(&part_path, &tmp_png_path);
    let _ = fs::remove_file(&part_path);

    let written_bytes = match encode_result {
        Ok(bytes) => bytes,
        Err(e) => {
            let _ = fs::remove_file(&tmp_png_path);
            return Err(e).context("validating downloaded image");
        }
    };

    if let Err(e) = fs::rename(&tmp_png_path, &destination) {
        let _ = fs::remove_file(&tmp_png_path);
        return Err(e).context("moving re-encoded image into place");
    }

    Ok(downloaded.max(written_bytes))
}

fn write_atomic(destination: &Path, data: &[u8]) -> Result<()> {
    is_safe_path(destination)?;
    let parent = destination.parent().context("destination has no parent")?;
    let file_name = destination
        .file_name()
        .and_then(|n| n.to_str())
        .context("invalid destination filename")?;
    let tmp_path = parent.join(format!(".{file_name}.tmp"));
    is_safe_path(&tmp_path)?;
    if tmp_path.exists() {
        let _ = fs::remove_file(&tmp_path);
    }

    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)?;
    file.write_all(data)?;
    file.flush()?;
    file.sync_all()?;
    drop(file);

    fs::rename(&tmp_path, destination)?;
    Ok(())
}

fn validate_and_reencode_image(src_path: &Path, dest_tmp_path: &Path) -> Result<u64> {
    let mut file = fs::File::open(src_path)?;
    let mut header_buf = [0u8; 1024];
    let read = file.read(&mut header_buf)?;
    drop(file);

    let prefix = &header_buf[..read];
    // Reject UTF-16 BOMs (not valid raster image headers; avoids UTF-16 XML/SVG smuggling)
    if prefix.starts_with(&[0xFF, 0xFE]) || prefix.starts_with(&[0xFE, 0xFF]) {
        bail!("Unsupported UTF-16 text/XML file");
    }
    let text = String::from_utf8_lossy(prefix).to_ascii_lowercase();
    let trimmed = text.trim_start_matches('\u{feff}').trim_start();
    if trimmed.starts_with("<svg")
        || trimmed.starts_with("<?xml")
        || trimmed.starts_with("<!doctype svg")
    {
        bail!("SVG files are not supported");
    }

    let mut limits = image::Limits::default();
    limits.max_image_width = Some(MAX_IMAGE_DIMENSION);
    limits.max_image_height = Some(MAX_IMAGE_DIMENSION);
    limits.max_alloc = Some(MAX_IMAGE_DECODE_ALLOC_BYTES);

    let mut dim_reader = image::ImageReader::open(src_path)?.with_guessed_format()?;
    dim_reader.limits(limits.clone());
    let (width, height) = dim_reader.into_dimensions()?;
    if width == 0 || height == 0 {
        bail!("Image has zero dimensions");
    }
    if width > MAX_IMAGE_DIMENSION || height > MAX_IMAGE_DIMENSION {
        bail!("Image dimensions exceed {MAX_IMAGE_DIMENSION}x{MAX_IMAGE_DIMENSION}");
    }
    if (width as u64) * (height as u64) > MAX_IMAGE_PIXELS {
        bail!("Image pixel count exceeds 50 million");
    }

    let mut reader = image::ImageReader::open(src_path)?.with_guessed_format()?;
    reader.limits(limits);
    let img = reader.decode().context("decoding image")?;

    let out_file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(dest_tmp_path)
        .with_context(|| format!("creating {}", dest_tmp_path.display()))?;
    let mut writer = BufWriter::new(out_file);
    img.write_to(&mut writer, image::ImageFormat::Png)
        .context("re-encoding image")?;
    writer.flush()?;
    let out_file = writer
        .into_inner()
        .map_err(|e| anyhow!("flushing buffered image: {}", e.error()))?;
    out_file.sync_all()?;
    Ok(out_file.metadata().map(|m| m.len()).unwrap_or(0))
}

// --- Helper Functions ---

fn append_query(url: &mut Url, query: &str) -> Result<()> {
    let query = query.trim().trim_start_matches('?');
    if query.is_empty() {
        return Ok(());
    }
    if query.contains('#') {
        bail!("--chapter-query must not contain '#'");
    }
    let pairs: Vec<(String, String)> = url::form_urlencoded::parse(query.as_bytes())
        .map(|(k, v)| (k.into_owned(), v.into_owned()))
        .collect();
    let mut pairs_mut = url.query_pairs_mut();
    for (k, v) in pairs {
        pairs_mut.append_pair(&k, &v);
    }
    Ok(())
}

fn collect_chapter_links(
    document: &Html,
    series_url: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
) -> Result<Vec<ChapterLink>> {
    let mut links = Vec::new();
    let mut seen = HashSet::new();
    if let Some(custom) = &args.chapter_selector {
        let selector =
            Selector::parse(custom).map_err(|e| anyhow!("invalid --chapter-selector: {e:?}"))?;
        add_links_from_selector(
            document,
            &selector,
            series_url,
            allowed_host,
            allowed_port,
            args.allow_external,
            &mut links,
            &mut seen,
        );
        if links.is_empty() {
            bail!("custom --chapter-selector found no chapter links");
        }
    } else {
        for selector_text in default_chapter_selectors() {
            if let Ok(selector) = Selector::parse(selector_text) {
                add_links_from_selector(
                    document,
                    &selector,
                    series_url,
                    allowed_host,
                    allowed_port,
                    args.allow_external,
                    &mut links,
                    &mut seen,
                );
            }
        }
        if links.is_empty() {
            let selector = Selector::parse("a[href]").expect("valid static selector");
            for element in document.select(&selector) {
                let href = element.value().attr("href").unwrap_or("");
                let text = element.text().collect::<Vec<_>>().join(" ");
                if looks_like_chapter(href, &text) {
                    try_add_chapter_url(
                        href,
                        &text,
                        series_url,
                        allowed_host,
                        allowed_port,
                        args.allow_external,
                        &mut links,
                        &mut seen,
                    );
                }
            }
        }
    }
    if args.reverse_chapters {
        links.reverse();
    }
    if links.len() > args.max_chapters {
        let dropped = links.len() - args.max_chapters;
        eprintln!(
            "Warning: truncating chapter list to --max-chapters={}; {} chapter(s) skipped",
            args.max_chapters, dropped
        );
        links.truncate(args.max_chapters);
    }
    if links.is_empty() {
        bail!("no chapter links found");
    }
    Ok(links)
}

fn add_links_from_selector(
    document: &Html,
    selector: &Selector,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
    links: &mut Vec<ChapterLink>,
    seen: &mut HashSet<Url>,
) {
    for element in document.select(selector) {
        let href = element.value().attr("href").unwrap_or("");
        let text = element.text().collect::<Vec<_>>().join(" ");
        try_add_chapter_url(
            href,
            &text,
            base,
            allowed_host,
            allowed_port,
            allow_external,
            links,
            seen,
        );
    }
}

fn normalize_and_validate_scraped_url(
    raw: &str,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
) -> Option<Url> {
    let raw = raw.trim();
    if raw.is_empty() {
        return None;
    }
    let mut url = base.join(raw).ok()?;
    url.set_fragment(None);
    if url.scheme() == "http" {
        let _ = url.set_scheme("https");
    }
    validate_target_url(&url, allowed_host, allowed_port, allow_external).ok()?;
    Some(url)
}

fn try_add_chapter_url(
    href: &str,
    text: &str,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    allow_external: bool,
    links: &mut Vec<ChapterLink>,
    seen: &mut HashSet<Url>,
) -> bool {
    let Some(url) = normalize_and_validate_scraped_url(
        href,
        base,
        allowed_host,
        allowed_port,
        allow_external,
    ) else {
        return false;
    };
    if url == *base {
        return false;
    }
    if seen.insert(url.clone()) {
        links.push(ChapterLink {
            url,
            name: clean_text(text),
        });
        true
    } else {
        false
    }
}

fn default_chapter_selectors() -> Vec<&'static str> {
    vec![
        "li.wp-manga-chapter a",
        ".wp-manga-chapter a",
        ".chapter-list a",
        ".chapters li a",
        "a.chapter-link",
        "a[href*='/chapter/']",
        "a[href*='/chap/']",
    ]
}

fn looks_like_chapter(href: &str, text: &str) -> bool {
    let href_lower = href.to_lowercase();
    if href_lower.contains("/chapter/") || href_lower.contains("/chap/") {
        return true;
    }
    let text_lower = text.to_lowercase();
    let keywords = [
        "chapter ",
        "chapter-",
        "chap ",
        "chap-",
        "ch ",
        "ch-",
        "episode ",
        "ep ",
    ];
    for kw in keywords {
        if let Some(idx) = text_lower.find(kw) {
            let after = &text_lower[idx + kw.len()..];
            if after.chars().next().map_or(false, |c| c.is_ascii_digit()) {
                return true;
            }
        }
    }
    false
}

fn extract_title(document: &Html, series_url: &Url, args: &Args) -> Result<String> {
    if let Some(custom) = &args.title_selector {
        let selector =
            Selector::parse(custom).map_err(|e| anyhow!("invalid --title-selector: {e:?}"))?;
        if let Some(element) = document.select(&selector).next() {
            let text = clean_text(&element.text().collect::<Vec<_>>().join(" "));
            if !text.is_empty() {
                return Ok(text);
            }
        }
    }
    for selector_text in ["h1", ".entry-title", ".series-title", "title"] {
        if let Ok(selector) = Selector::parse(selector_text) {
            if let Some(element) = document.select(&selector).next() {
                let text = clean_text(&element.text().collect::<Vec<_>>().join(" "));
                if !text.is_empty() {
                    return Ok(text);
                }
            }
        }
    }
    let segments: Vec<&str> = series_url
        .path_segments()
        .map(|s| s.filter(|seg| !seg.is_empty()).collect())
        .unwrap_or_default();
    let slug = segments
        .last()
        .map(|s| s.to_string())
        .unwrap_or_else(|| series_url.host_str().unwrap_or("series").to_string());
    Ok(clean_text(&slug))
}

fn collect_image_urls(
    document: &Html,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
) -> Result<Vec<Url>> {
    let mut urls = Vec::new();
    let mut seen = HashSet::new();
    if let Some(custom) = &args.image_selector {
        let selector =
            Selector::parse(custom).map_err(|e| anyhow!("invalid --image-selector: {e:?}"))?;
        collect_images_with_selector(
            document,
            &selector,
            base,
            allowed_host,
            allowed_port,
            args,
            &mut urls,
            &mut seen,
        );
        if !urls.is_empty() {
            return Ok(urls);
        }
    }
    for selector_text in default_image_selectors() {
        if let Ok(selector) = Selector::parse(selector_text) {
            collect_images_with_selector(
                document,
                &selector,
                base,
                allowed_host,
                allowed_port,
                args,
                &mut urls,
                &mut seen,
            );
            if !urls.is_empty() {
                return Ok(urls);
            }
        }
    }
    Ok(urls)
}

fn collect_images_with_selector(
    document: &Html,
    selector: &Selector,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
    urls: &mut Vec<Url>,
    seen: &mut HashSet<Url>,
) {
    for element in document.select(selector) {
        if let Some(url) = image_url_from_element(element, base, allowed_host, allowed_port, args) {
            if is_obvious_non_content(&url) {
                continue;
            }
            if seen.insert(url.clone()) {
                urls.push(url);
            }
        }
    }
}

fn image_url_from_element(
    element: ElementRef,
    base: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
) -> Option<Url> {
    let mut attrs: Vec<String> = Vec::new();
    if let Some(custom) = &args.image_attr {
        attrs.push(custom.clone());
    }
    for attr in [
        "src",
        "data-src",
        "data-lazy-src",
        "data-original",
        "data-url",
        "srcset",
    ] {
        attrs.push(attr.to_string());
    }
    for attr in attrs {
        if let Some(value) = element.value().attr(&attr) {
            if let Some(raw_url) = parse_image_attr(&attr, value) {
                if let Some(url) = normalize_and_validate_scraped_url(
                    raw_url,
                    base,
                    allowed_host,
                    allowed_port,
                    args.allow_external,
                ) {
                    return Some(url);
                }
            }
        }
    }
    None
}

fn parse_image_attr<'a>(attr_name: &str, value: &'a str) -> Option<&'a str> {
    let value = value.trim();
    if value.is_empty() || value.starts_with("data:") || value.starts_with("javascript:") {
        return None;
    }
    let candidate = if attr_name.to_ascii_lowercase().ends_with("srcset") {
        let last_entry = value.split(',').last().unwrap_or(value).trim();
        last_entry.split_whitespace().next().unwrap_or(last_entry)
    } else {
        value
    };
    if candidate.is_empty() {
        None
    } else {
        Some(candidate)
    }
}

fn is_obvious_non_content(url: &Url) -> bool {
    let path = url.path().to_lowercase();
    let bad = [
        "logo",
        "banner",
        "icon",
        "avatar",
        "ads",
        "advert",
        "tracking",
        "pixel",
        "favicon",
    ];
    bad.iter().any(|word| path.contains(word))
}

fn default_image_selectors() -> Vec<&'static str> {
    vec![
        "div.reading-content img",
        "div.page-break img",
        "img.wp-manga-chapter-img",
        "#readerarea img",
        ".chapter-images img",
        "article img",
        "main img",
        "img",
    ]
}

fn find_next_url(
    document: &Html,
    current: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
) -> Result<Option<Url>> {
    if let Some(custom) = &args.next_selector {
        let selector =
            Selector::parse(custom).map_err(|e| anyhow!("invalid --next-selector: {e:?}"))?;
        if let Some(url) =
            next_from_selector(document, &selector, current, allowed_host, allowed_port, args)
        {
            return Ok(Some(url));
        }
    }
    if args.follow_next {
        for selector_text in default_next_selectors() {
            if let Ok(selector) = Selector::parse(selector_text) {
                if let Some(url) = next_from_selector(
                    document,
                    &selector,
                    current,
                    allowed_host,
                    allowed_port,
                    args,
                ) {
                    return Ok(Some(url));
                }
            }
        }
    }
    Ok(None)
}

fn next_from_selector(
    document: &Html,
    selector: &Selector,
    current: &Url,
    allowed_host: &str,
    allowed_port: u16,
    args: &Args,
) -> Option<Url> {
    for element in document.select(selector) {
        if let Some(href) = element.value().attr("href") {
            if let Some(url) = normalize_and_validate_scraped_url(
                href,
                current,
                allowed_host,
                allowed_port,
                args.allow_external,
            ) {
                if url != *current {
                    return Some(url);
                }
            }
        }
    }
    None
}

fn default_next_selectors() -> Vec<&'static str> {
    vec![
        "a.next_page",
        "a[rel=next]",
        ".next-page a",
        "a.next",
        "li.next a",
    ]
}

fn is_forbidden_unicode_format(ch: char) -> bool {
    matches!(
        ch,
        '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
            | '\u{FEFF}'
    )
}

fn sanitize_for_terminal(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        if ch == '\n' || ch == '\r' || ch == '\t' {
            out.push(' ');
        } else if ch.is_control() || is_forbidden_unicode_format(ch) {
            continue;
        } else {
            out.push(ch);
        }
    }
    out
}

fn sanitize_component_inner(input: &str) -> String {
    let mut cleaned = String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            '/' | '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|' | '\0' => cleaned.push('_'),
            ch if ch.is_control() || is_forbidden_unicode_format(ch) => {}
            ch => cleaned.push(ch),
        }
    }
    let cleaned = cleaned.split_whitespace().collect::<Vec<_>>().join(" ");
    let cleaned = cleaned.trim().trim_matches('.').trim();
    cleaned.chars().take(80).collect()
}

fn is_windows_reserved_name(name: &str) -> bool {
    const WINDOWS_RESERVED: &[&str] = &[
        "con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7",
        "com8", "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9",
    ];
    let base = name
        .split('.')
        .next()
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    WINDOWS_RESERVED.contains(&base.as_str())
}

fn sanitize_single_component(raw: &str) -> String {
    let cleaned = sanitize_component_inner(raw);
    if cleaned.is_empty() {
        return String::new();
    }
    if is_windows_reserved_name(&cleaned) {
        format!("_{cleaned}").chars().take(80).collect()
    } else {
        cleaned
    }
}

fn sanitize_component(input: &str, fallback: &str) -> String {
    let primary = sanitize_single_component(input);
    if !primary.is_empty() {
        return primary;
    }
    let secondary = sanitize_single_component(fallback);
    if !secondary.is_empty() {
        return secondary;
    }
    "item".to_string()
}

fn clean_text(input: &str) -> String {
    input.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn chapter_dir_name(index: usize, chapter: &ChapterLink) -> String {
    let mut name = clean_text(&chapter.name);
    if name.is_empty() {
        let segments: Vec<&str> = chapter
            .url
            .path_segments()
            .map(|s| s.filter(|seg| !seg.is_empty()).collect())
            .unwrap_or_default();
        name = segments
            .last()
            .map(|s| clean_text(s))
            .unwrap_or_else(|| format!("chapter-{index:03}"));
    }
    if name.is_empty() {
        name = format!("chapter-{index:03}");
    }
    let combined = format!("{index:03} - {name}");
    sanitize_component(&combined, &format!("chapter-{index:03}"))
}

fn unique_name(name: String, used: &mut HashSet<String>) -> String {
    if used.insert(name.clone()) {
        return name;
    }
    for suffix in 2..=10_000u32 {
        let candidate = format!("{name} - {suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
    }
    let mut fallback = format!("{name} - {}", used.len());
    while !used.insert(fallback.clone()) {
        fallback.push('_');
    }
    fallback
}

fn truncate_for_error(input: &str, max_chars: usize) -> String {
    let sanitized = sanitize_for_terminal(input);
    let mut out: String = sanitized.chars().take(max_chars).collect();
    if sanitized.chars().count() > max_chars {
        out.push_str("...");
    }
    out
}

fn throttle(ms: u64) {
    if ms > 0 {
        thread::sleep(Duration::from_millis(ms));
    }
}

// --- Security Tests ---
#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    #[test]
    fn test_ssrf_private_ips() {
        assert!(is_private_ip(&IpAddr::from_str("127.0.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("10.0.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("192.168.1.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("169.254.169.254").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("224.0.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("198.18.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("240.0.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("::1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("::ffff:127.0.0.1").unwrap()));
        assert!(is_private_ip(
            &IpAddr::from_str("::ffff:169.254.169.254").unwrap()
        ));
        assert!(is_private_ip(&IpAddr::from_str("64:ff9b::127.0.0.1").unwrap()));
        assert!(is_private_ip(&IpAddr::from_str("2001::1").unwrap()));
        assert!(!is_private_ip(&IpAddr::from_str("8.8.8.8").unwrap()));
        assert!(!is_private_ip(&IpAddr::from_str("::ffff:8.8.8.8").unwrap()));
    }

    #[test]
    fn test_validate_target_url_blocks_ip_literals_creds_and_ports() {
        let local_v4 = Url::parse("https://127.0.0.1/admin").unwrap();
        assert!(validate_target_url(&local_v4, "127.0.0.1", 443, true).is_err());

        let mapped_v6 = Url::parse("https://[::ffff:169.254.169.254]/latest").unwrap();
        assert!(validate_target_url(&mapped_v6, "::ffff:169.254.169.254", 443, true).is_err());

        let creds = Url::parse("https://user:pass@comix.to/series").unwrap();
        assert!(validate_target_url(&creds, "comix.to", 443, false).is_err());

        let insecure = Url::parse("http://comix.to/series").unwrap();
        assert!(validate_target_url(&insecure, "comix.to", 443, false).is_err());

        let bad_port = Url::parse("https://comix.to:6379/series").unwrap();
        assert!(validate_target_url(&bad_port, "comix.to", 443, true).is_err());

        let external = Url::parse("https://evil.com/img.png").unwrap();
        assert!(validate_target_url(&external, "comix.to", 443, false).is_err());
        assert!(validate_target_url(&external, "comix.to", 443, true).is_ok());
    }

    #[test]
    fn test_cookie_isolation_host_allowed() {
        assert!(host_allowed("comix.to", "comix.to"));
        assert!(host_allowed("cdn.comix.to", "comix.to"));
        assert!(!host_allowed("evilcomix.to", "comix.to"));
        assert!(!host_allowed("comix.to.evil.com", "comix.to"));

        assert!(is_exact_host("Comix.to", "comix.to"));
        assert!(!is_exact_host("cdn.comix.to", "comix.to"));
    }

    #[test]
    fn test_retry_after_cap() {
        let mut headers = HeaderMap::new();
        headers.insert(RETRY_AFTER, HeaderValue::from_static("3600"));
        assert_eq!(parse_retry_after(&headers), 60);
    }

    #[test]
    fn test_path_traversal_sanitize() {
        let malicious = "../../../etc/passwd";
        let sanitized = sanitize_component(malicious, "fallback");
        assert!(!sanitized.contains(".."));
        assert!(!sanitized.contains('/'));

        let from_empty = sanitize_component("...", "../evil:host");
        assert!(!from_empty.contains('/'));
        assert!(!from_empty.contains(':'));
    }

    #[test]
    fn test_terminal_sanitization() {
        let dirty = "Title\x1b[31mFAKE\x07\u{202E}txt\nLine2";
        let clean = sanitize_for_terminal(dirty);
        assert!(!clean.contains('\x1b'));
        assert!(!clean.contains('\x07'));
        assert!(!clean.contains('\u{202E}'));
        assert!(!clean.contains('\n'));
    }

    #[test]
    fn test_parse_image_attr_commas() {
        let cdn_url = "https://cdn.example.com/image/w_800,q_auto/01.jpg";
        assert_eq!(parse_image_attr("src", cdn_url), Some(cdn_url));

        let srcset =
            "https://cdn.example.com/01-sm.jpg 400w, https://cdn.example.com/01-lg.jpg 1200w";
        assert_eq!(
            parse_image_attr("srcset", srcset),
            Some("https://cdn.example.com/01-lg.jpg")
        );
    }

    #[test]
    fn unique_name_is_bounded_and_unique() {
        let mut used = HashSet::new();
        used.insert("page".to_string());
        for _ in 0..50 {
            let name = unique_name("page".to_string(), &mut used);
            assert!(used.contains(&name));
        }
        assert_eq!(used.len(), 51);
    }

    #[test]
    fn sanitize_component_blocks_windows_reserved_names() {
        assert_ne!(sanitize_component("con", "fallback"), "con");
        assert_ne!(sanitize_component("nul.png", "fallback"), "nul.png");
        assert_ne!(sanitize_component("con .png", "fallback"), "con .png");
        assert_ne!(sanitize_component("...", "con"), "con");
        assert_ne!(sanitize_component("COM1", "fallback"), "COM1");
        assert_eq!(sanitize_component("Chapter 12", "fallback"), "Chapter 12");
    }

    #[test]
    fn safe_child_path_rejects_symlinked_ancestor_inside_base() {
        let dir = std::env::temp_dir().join(format!("comixdl_test_{}", std::process::id()));
        let base = dir.join("base");
        let real = dir.join("real");
        let link = base.join("link");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&base).unwrap();
        fs::create_dir_all(&real).unwrap();
        let canonical_base = fs::canonicalize(&base).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&real, &link).unwrap();
        let victim = canonical_base.join("link").join("out.png");
        let result = is_safe_child_path(&canonical_base, &victim);
        let _ = fs::remove_dir_all(&dir);
        #[cfg(unix)]
        assert!(
            result.is_err(),
            "symlinked ancestor inside base must be rejected"
        );
    }

    #[test]
    fn test_image_content_type_filter() {
        assert!(is_acceptable_image_content_type("image/jpeg"));
        assert!(is_acceptable_image_content_type("image/webp; charset=utf-8"));
        assert!(is_acceptable_image_content_type("application/octet-stream"));
        assert!(!is_acceptable_image_content_type("text/html; charset=utf-8"));
        assert!(!is_acceptable_image_content_type("image/svg+xml"));
    }

    #[test]
    fn test_cookie_validation() {
        assert!(validate_cookie_value("session=abc123", "test").is_ok());
        assert!(validate_cookie_value("", "test").is_ok());
        assert!(validate_cookie_value("not_a_cookie", "test").is_err());
        assert!(validate_cookie_value("session=abc\nX-Injected: 1", "test").is_err());
    }
}
