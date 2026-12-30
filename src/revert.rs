// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (c) 2026 Faiz

use anyhow::{Result, bail};
use hmac::{Hmac, Mac};
use serde_json::json;
use sha1::Sha1;
use std::collections::HashMap;
use std::sync::{LazyLock, RwLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tracing::{debug, error, info, warn};

type HmacSha1 = Hmac<Sha1>;

struct CacheEntry {
    token: String,
    expires_at: Instant,
}

pub struct MfaCache {
    entries: RwLock<HashMap<String, CacheEntry>>,
    ttl: Duration,
}

impl MfaCache {
    pub fn new() -> Self {
        Self {
            entries: RwLock::new(HashMap::new()),
            ttl: Duration::from_secs(270),
        }
    }
}

impl Default for MfaCache {
    fn default() -> Self {
        Self::new()
    }
}

impl MfaCache {
    pub fn get(&self, guild_id: &str) -> Option<String> {
        let read = self.entries.read().ok()?;
        if let Some(entry) = read.get(guild_id).filter(|e| Instant::now() < e.expires_at) {
            return Some(entry.token.clone());
        }
        None
    }

    pub fn set(&self, guild_id: &str, token: &str) {
        if let Ok(mut write) = self.entries.write() {
            write.insert(
                guild_id.to_string(),
                CacheEntry {
                    token: token.to_string(),
                    expires_at: Instant::now() + self.ttl,
                },
            );
        }
    }

    pub fn invalidate(&self, guild_id: &str) {
        if let Ok(mut write) = self.entries.write() {
            write.remove(guild_id);
        }
    }
}

static MFA_CACHE: LazyLock<MfaCache> = LazyLock::new(MfaCache::new);

fn delay(resp: &wreq::Response) -> f64 {
    resp.headers()
        .get("Retry-After")
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(1.0)
        .min(5.0)
}

fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = y - if m <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

/// يستخرج توقيت سيرفر ديسكورد بالثواني من هيدر Date لتفادي أي اختلاف في ساعة الجهاز أو الهوست
fn extract_discord_unix_secs(resp: &wreq::Response) -> u64 {
    if let Some(date_str) = resp.headers().get("date").and_then(|v| v.to_str().ok()) {
        // Format: "Fri, 20 Nov 2026 18:23:20 GMT"
        let parts: Vec<&str> = date_str.split_whitespace().collect();
        if parts.len() >= 5 {
            let day = parts[1].parse::<i64>().ok();
            let month = match parts[2] {
                "Jan" => Some(1),
                "Feb" => Some(2),
                "Mar" => Some(3),
                "Apr" => Some(4),
                "May" => Some(5),
                "Jun" => Some(6),
                "Jul" => Some(7),
                "Aug" => Some(8),
                "Sep" => Some(9),
                "Oct" => Some(10),
                "Nov" => Some(11),
                "Dec" => Some(12),
                _ => None,
            };
            let year = parts[3].parse::<i64>().ok();
            let time_parts: Vec<&str> = parts[4].split(':').collect();
            if let (Some(d), Some(m), Some(y)) = (day, month, year)
                && time_parts.len() == 3
                && let (Ok(hh), Ok(mm), Ok(ss)) = (
                    time_parts[0].parse::<i64>(),
                    time_parts[1].parse::<i64>(),
                    time_parts[2].parse::<i64>(),
                )
            {
                let secs = days_from_civil(y, m, d) * 86400 + hh * 3600 + mm * 60 + ss;
                if secs > 0 {
                    return secs as u64;
                }
            }
        }
    }

    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn decode_base32_secret(secret: &str) -> Result<Vec<u8>> {
    let mut bits: u32 = 0;
    let mut bit_count: u8 = 0;
    let mut out = Vec::new();

    for ch in secret.chars() {
        if ch.is_whitespace() || ch == '-' || ch == '=' {
            continue;
        }
        let val = match ch.to_ascii_uppercase() {
            'A'..='Z' => (ch.to_ascii_uppercase() as u8) - b'A',
            '2'..='7' => (ch as u8) - b'2' + 26,
            _ => bail!("invalid base32 character in two_fa_secret: '{ch}'"),
        };

        bits = (bits << 5) | u32::from(val);
        bit_count += 5;

        if bit_count >= 8 {
            bit_count -= 8;
            out.push(((bits >> bit_count) & 0xff) as u8);
        }
    }

    if out.is_empty() {
        bail!("two_fa_secret is empty after decoding");
    }
    Ok(out)
}

fn generate_totp_code(secret: &str, unix_secs: u64) -> Result<String> {
    let key = decode_base32_secret(secret)?;
    let counter = unix_secs / 30;

    let mut mac = HmacSha1::new_from_slice(&key)?;
    mac.update(&counter.to_be_bytes());
    let hash = mac.finalize().into_bytes();

    let offset = (hash[19] & 0x0f) as usize;
    let binary = ((u32::from(hash[offset]) & 0x7f) << 24)
        | (u32::from(hash[offset + 1]) << 16)
        | (u32::from(hash[offset + 2]) << 8)
        | u32::from(hash[offset + 3]);

    let otp = binary % 1_000_000;
    Ok(format!("{otp:06}"))
}

async fn submit_mfa_finish(
    http_client: &wreq::Client,
    ticket: &str,
    mfa_type: &str,
    data: &str,
) -> Result<Option<String>> {
    let mfa_payload = json!({
        "ticket": ticket,
        "mfa_type": mfa_type,
        "data": data
    });

    let mfa_resp = http_client
        .post("https://discord.com/api/v9/mfa/finish")
        .header("Content-Type", "application/json")
        .body(mfa_payload.to_string())
        .send()
        .await?;

    let mfa_status = mfa_resp.status();
    if !mfa_status.is_success() {
        let err_body = mfa_resp.text().await.unwrap_or_default();
        error!("mfa finish ({mfa_type}) failed: status={mfa_status} body={err_body}");
        return Ok(None);
    }

    let mfa_body: serde_json::Value = mfa_resp.json().await.unwrap_or_default();
    Ok(mfa_body
        .get("token")
        .and_then(|t| t.as_str())
        .map(|s| s.to_string()))
}

pub async fn revert_vanity(
    http_client: &wreq::Client,
    guild_id: &str,
    target_code: &str,
    password: Option<&str>,
    two_fa_secret: Option<&str>,
) -> Result<bool> {
    let start = Instant::now();
    let url = format!("https://discord.com/api/v9/guilds/{guild_id}/vanity-url");
    let payload = json!({ "code": target_code });

    debug!("dispatching vanity revert request for guild {guild_id}: code={target_code}");

    if let Some(cached_token) = MFA_CACHE.get(guild_id) {
        debug!("reusing cached 270s mfa token for guild {guild_id}");
        let mut cached_resp = http_client
            .patch(&url)
            .header("Content-Type", "application/json")
            .header("X-Discord-MFA-Authorization", &cached_token)
            .body(payload.to_string())
            .send()
            .await?;

        let mut cached_status = cached_resp.status();
        if cached_status.as_u16() == 429 {
            let wait = delay(&cached_resp);
            warn!("rate limited (429) on cached mfa revert, retrying in {wait:.1}s");
            tokio::time::sleep(Duration::from_secs_f64(wait)).await;

            cached_resp = http_client
                .patch(&url)
                .header("Content-Type", "application/json")
                .header("X-Discord-MFA-Authorization", &cached_token)
                .body(payload.to_string())
                .send()
                .await?;
            cached_status = cached_resp.status();
        }

        if cached_status.is_success() {
            let elapsed = start.elapsed().as_millis();
            info!("vanity successfully reverted to '{target_code}' using cached mfa [{elapsed}ms]");
            return Ok(true);
        } else if cached_status.as_u16() != 429 {
            debug!("cached mfa token invalid or expired, clearing from cache");
            MFA_CACHE.invalidate(guild_id);
        }
    }

    let mut resp = http_client
        .patch(&url)
        .header("Content-Type", "application/json")
        .body(payload.to_string())
        .send()
        .await?;

    let mut status = resp.status();
    if status.as_u16() == 429 {
        let wait = delay(&resp);
        warn!("rate limited (429) on vanity revert, retrying in {wait:.1}s");
        tokio::time::sleep(Duration::from_secs_f64(wait)).await;

        resp = http_client
            .patch(&url)
            .header("Content-Type", "application/json")
            .body(payload.to_string())
            .send()
            .await?;
        status = resp.status();
    }

    if status.is_success() {
        let elapsed = start.elapsed().as_millis();
        info!("vanity successfully reverted to '{target_code}' [{elapsed}ms]");
        return Ok(true);
    }

    if status.as_u16() == 401 {
        let server_unix_secs = extract_discord_unix_secs(&resp);
        let body_text = resp.text().await.unwrap_or_default();
        let body: serde_json::Value = serde_json::from_str(&body_text).unwrap_or_default();

        let ticket = match body
            .get("mfa")
            .and_then(|m| m.get("ticket"))
            .and_then(|t| t.as_str())
        {
            Some(t) => t,
            None => {
                error!("vanity revert 401 unauthorized without mfa ticket");
                return Ok(false);
            }
        };

        let methods: Vec<&str> = body
            .get("mfa")
            .and_then(|m| m.get("methods"))
            .and_then(|arr| arr.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|item| item.get("type").and_then(|t| t.as_str()))
                    .collect()
            })
            .unwrap_or_default();

        debug!("mfa ticket received, allowed methods={methods:?}");

        let mut acquired_mfa_token: Option<String> = None;

        // 1. إذا كان totp متاحاً ومفتاح two_fa_secret موجوداً في config.toml
        if (methods.is_empty() || methods.contains(&"totp"))
            && let Some(secret) = two_fa_secret.filter(|s| !s.trim().is_empty())
        {
            match generate_totp_code(secret, server_unix_secs) {
                Ok(code) => {
                    info!("authenticating mfa via totp (synced server time)");
                    acquired_mfa_token =
                        submit_mfa_finish(http_client, ticket, "totp", &code).await?;
                }
                Err(e) => {
                    error!("failed to generate totp code from two_fa_secret: {e}");
                }
            }
        }

        // 2. إذا لم ينجح totp أو كان ديسكورد يطلب password
        if acquired_mfa_token.is_none()
            && (methods.is_empty() || methods.contains(&"password"))
            && let Some(pwd) = password.filter(|p| !p.trim().is_empty())
        {
            info!("authenticating mfa via account password");
            acquired_mfa_token =
                submit_mfa_finish(http_client, ticket, "password", pwd).await?;
        }

        let mfa_token = match acquired_mfa_token {
            Some(t) => t,
            None => {
                error!("failed to complete mfa authorization (check two_fa_secret / password in config.toml)");
                return Ok(false);
            }
        };

        MFA_CACHE.set(guild_id, &mfa_token);
        debug!("mfa token cached for 270s, retrying vanity revert");

        let mut retry_resp = http_client
            .patch(&url)
            .header("Content-Type", "application/json")
            .header("X-Discord-MFA-Authorization", &mfa_token)
            .body(payload.to_string())
            .send()
            .await?;

        let mut retry_status = retry_resp.status();
        if retry_status.as_u16() == 429 {
            let wait = delay(&retry_resp);
            warn!("rate limited (429) on mfa vanity revert, retrying in {wait:.1}s");
            tokio::time::sleep(Duration::from_secs_f64(wait)).await;

            retry_resp = http_client
                .patch(&url)
                .header("Content-Type", "application/json")
                .header("X-Discord-MFA-Authorization", &mfa_token)
                .body(payload.to_string())
                .send()
                .await?;
            retry_status = retry_resp.status();
        }

        if retry_status.is_success() {
            let elapsed = start.elapsed().as_millis();
            info!("vanity successfully reverted to '{target_code}' with mfa [{elapsed}ms]");
            return Ok(true);
        } else {
            let err = retry_resp.text().await.unwrap_or_default();
            error!("vanity revert with mfa failed: status={retry_status} body={err}");
            return Ok(false);
        }
    }

    let err_text = resp.text().await.unwrap_or_default();
    error!("vanity revert failed: status={status} body={err_text}");
    Ok(false)
}