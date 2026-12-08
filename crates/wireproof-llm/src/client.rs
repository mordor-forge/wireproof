//! The [`LlmClient`] trait and an OpenAI-compatible chat-completions client.
//!
//! Secret handling rules:
//! * the configuration only names the environment variable holding the key;
//! * the key is read with `std::env::var` at call time, never stored;
//! * `Debug` output redacts URL credentials and query strings;
//! * error messages have the key (and any `Bearer` token) scrubbed.

use std::fmt;
use std::thread;
use std::time::Duration;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

/// Chat role.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Role {
    /// System instructions.
    System,
    /// User turn.
    User,
    /// Assistant turn.
    Assistant,
}

/// One chat message.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChatMessage {
    /// Role.
    pub role: Role,
    /// Text content.
    pub content: String,
}

impl ChatMessage {
    /// System message.
    pub fn system(content: impl Into<String>) -> Self {
        Self {
            role: Role::System,
            content: content.into(),
        }
    }

    /// User message.
    pub fn user(content: impl Into<String>) -> Self {
        Self {
            role: Role::User,
            content: content.into(),
        }
    }
}

/// A completion request.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompletionRequest {
    /// Conversation.
    pub messages: Vec<ChatMessage>,
    /// Maximum completion tokens.
    #[serde(default)]
    pub max_tokens: Option<u32>,
    /// Sampling temperature override.
    #[serde(default)]
    pub temperature: Option<f32>,
    /// Ask the endpoint for a JSON object response.
    #[serde(default)]
    pub json_mode: bool,
}

impl CompletionRequest {
    /// System + user request with defaults.
    pub fn new(system: impl Into<String>, user: impl Into<String>) -> Self {
        Self {
            messages: vec![ChatMessage::system(system), ChatMessage::user(user)],
            max_tokens: None,
            temperature: None,
            json_mode: false,
        }
    }
}

/// Token accounting, when the endpoint reports it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Usage {
    /// Prompt tokens.
    pub prompt_tokens: u64,
    /// Completion tokens.
    pub completion_tokens: u64,
}

/// A completion response.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompletionResponse {
    /// Assistant text.
    pub content: String,
    /// Model that answered.
    pub model: String,
    /// Finish reason, if reported.
    pub finish_reason: Option<String>,
    /// Usage, if reported.
    pub usage: Option<Usage>,
}

/// LLM failures.
#[derive(Debug, thiserror::Error)]
pub enum LlmError {
    /// A key variable is configured but unset or empty.
    #[error("API key environment variable `{0}` is unset or empty")]
    MissingApiKey(String),
    /// Invalid configuration.
    #[error("invalid LLM configuration: {0}")]
    Config(String),
    /// Non-retryable HTTP status.
    #[error("HTTP {status}: {body}")]
    Http {
        /// Status code.
        status: u16,
        /// Redacted, truncated response body.
        body: String,
    },
    /// Connection / I/O failure.
    #[error("transport error: {0}")]
    Transport(String),
    /// The response was not a valid chat completion.
    #[error("malformed completion response: {0}")]
    Decode(String),
    /// Every retry failed.
    #[error("gave up after {attempts} attempts; last error: {last}")]
    RetriesExhausted {
        /// Attempts made.
        attempts: u32,
        /// Last error.
        last: Box<LlmError>,
    },
    /// A scripted mock ran out of responses.
    #[error("scripted mock exhausted after {0} responses")]
    MockExhausted(usize),
}

/// Anything that can complete a chat conversation.
pub trait LlmClient {
    /// Completes `req`.
    fn complete(&self, req: &CompletionRequest) -> Result<CompletionResponse, LlmError>;
}

fn default_timeout() -> u64 {
    60
}
fn default_retries() -> u32 {
    2
}
fn default_backoff() -> u64 {
    500
}

/// Configuration of [`OpenAiCompatClient`]. Holds no secret material.
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpenAiCompatConfig {
    /// Base URL ending in the API version, e.g. `http://127.0.0.1:8888/v1`.
    pub base_url: String,
    /// Model name sent to the endpoint.
    pub model: String,
    /// Environment variable holding the API key; empty for keyless endpoints.
    #[serde(default)]
    pub api_key_env: String,
    /// Per-request timeout.
    #[serde(default = "default_timeout")]
    pub timeout_secs: u64,
    /// Retries after the first attempt (on 429, 5xx and transport errors).
    #[serde(default = "default_retries")]
    pub max_retries: u32,
    /// Default sampling temperature.
    #[serde(default)]
    pub temperature: f32,
    /// Base backoff; doubles per retry unless the server sends `Retry-After`.
    #[serde(default = "default_backoff")]
    pub retry_backoff_ms: u64,
}

/// Splits what follows `scheme://` into the authority and the rest. As in
/// WHATWG URL parsing for http(s), the authority ends at the first `/`, `?`,
/// `#` or `\`, so `https://host?key=…` has authority `host`.
fn split_authority(rest: &str) -> (&str, &str) {
    rest.split_at(rest.find(['/', '?', '#', '\\']).unwrap_or(rest.len()))
}

/// Redacts URL userinfo, query strings and fragments.
pub fn redact_url(url: &str) -> String {
    let (scheme, rest) = url.split_once("://").unwrap_or(("", url));
    let (authority, tail) = split_authority(rest);
    let authority = match authority.rsplit_once('@') {
        Some((_, host)) => format!("[REDACTED]@{host}"),
        None => authority.to_string(),
    };
    // Keep the path; everything from the first `?` or `#` on may carry secrets.
    let tail = match tail.find(['?', '#']) {
        Some(i) => format!("{}[REDACTED]", &tail[..=i]),
        None => tail.to_string(),
    };
    if scheme.is_empty() {
        format!("{authority}{tail}")
    } else {
        format!("{scheme}://{authority}{tail}")
    }
}

impl fmt::Debug for OpenAiCompatConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OpenAiCompatConfig")
            .field("base_url", &redact_url(&self.base_url))
            .field("model", &self.model)
            .field("api_key_env", &self.api_key_env)
            .field("timeout_secs", &self.timeout_secs)
            .field("max_retries", &self.max_retries)
            .field("temperature", &self.temperature)
            .field("retry_backoff_ms", &self.retry_backoff_ms)
            .finish()
    }
}

impl OpenAiCompatConfig {
    /// Keyless config for a local endpoint.
    pub fn local(base_url: impl Into<String>, model: impl Into<String>) -> Self {
        Self {
            base_url: base_url.into(),
            model: model.into(),
            api_key_env: String::new(),
            timeout_secs: default_timeout(),
            max_retries: default_retries(),
            temperature: 0.0,
            retry_backoff_ms: default_backoff(),
        }
    }

    /// Rejects malformed URLs and credentials embedded in the URL.
    pub fn validate(&self) -> Result<(), LlmError> {
        let Some((scheme, rest)) = self.base_url.split_once("://") else {
            return Err(LlmError::Config(
                "base_url must start with http:// or https://".into(),
            ));
        };
        if scheme != "http" && scheme != "https" {
            return Err(LlmError::Config(format!("unsupported scheme `{scheme}`")));
        }
        let (authority, _) = split_authority(rest);
        if authority.contains('@') {
            return Err(LlmError::Config(
                "credentials in base_url are not allowed; use api_key_env".into(),
            ));
        }
        if self.base_url.contains(['?', '#']) {
            return Err(LlmError::Config(
                "base_url must not carry a query string or fragment".into(),
            ));
        }
        if self.model.trim().is_empty() {
            return Err(LlmError::Config("model is empty".into()));
        }
        if self.timeout_secs == 0 {
            return Err(LlmError::Config("timeout_secs must be > 0".into()));
        }
        if !self.temperature.is_finite() || self.temperature < 0.0 {
            return Err(LlmError::Config(
                "temperature must be finite and >= 0".into(),
            ));
        }
        Ok(())
    }

    fn is_loopback(&self) -> bool {
        let rest = self.base_url.split_once("://").map_or("", |(_, r)| r);
        let (host, _) = split_authority(rest);
        let host = host
            .strip_prefix('[')
            .and_then(|h| h.split_once(']'))
            .map_or_else(
                || host.rsplit_once(':').map_or(host, |(h, _)| h),
                |(h, _)| h,
            );
        host == "localhost"
            || host == "::1"
            || host
                .parse::<std::net::Ipv4Addr>()
                .is_ok_and(|ip| ip.is_loopback())
    }
}

type EnvLookup = fn(&str) -> Option<String>;
type Sleeper = fn(Duration);

fn process_env(name: &str) -> Option<String> {
    std::env::var(name).ok()
}

/// OpenAI-compatible `/chat/completions` client (blocking, bounded retries).
pub struct OpenAiCompatClient {
    config: OpenAiCompatConfig,
    agent: ureq::Agent,
    env_lookup: EnvLookup,
    sleeper: Sleeper,
}

impl fmt::Debug for OpenAiCompatClient {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OpenAiCompatClient")
            .field("config", &self.config)
            .field("api_key", &"[read from environment at call time]")
            .finish()
    }
}

const MAX_ERROR_BODY: usize = 512;

impl OpenAiCompatClient {
    /// Builds a client after validating `config`. Loopback endpoints bypass
    /// environment proxies; remote endpoints honour them.
    pub fn new(config: OpenAiCompatConfig) -> Result<Self, LlmError> {
        config.validate()?;
        let proxy = if config.is_loopback() {
            None
        } else {
            ureq::Proxy::try_from_env()
        };
        let agent: ureq::Agent = ureq::Agent::config_builder()
            .timeout_global(Some(Duration::from_secs(config.timeout_secs)))
            .http_status_as_error(false)
            .proxy(proxy)
            .build()
            .into();
        Ok(Self {
            config,
            agent,
            env_lookup: process_env,
            sleeper: thread::sleep,
        })
    }

    /// Replaces the environment lookup used to resolve `api_key_env` at call
    /// time (embedding hosts and tests; the default is `std::env::var`).
    pub fn with_env_lookup(mut self, lookup: EnvLookup) -> Self {
        self.env_lookup = lookup;
        self
    }

    /// Replaces the backoff sleeper (tests).
    pub fn with_sleeper(mut self, sleeper: Sleeper) -> Self {
        self.sleeper = sleeper;
        self
    }

    /// The configuration.
    pub fn config(&self) -> &OpenAiCompatConfig {
        &self.config
    }

    fn api_key(&self) -> Result<Option<String>, LlmError> {
        if self.config.api_key_env.trim().is_empty() {
            return Ok(None);
        }
        match (self.env_lookup)(&self.config.api_key_env) {
            Some(k) if !k.trim().is_empty() => Ok(Some(k)),
            _ => Err(LlmError::MissingApiKey(self.config.api_key_env.clone())),
        }
    }

    fn body(&self, req: &CompletionRequest) -> Value {
        let mut body = json!({
            "model": self.config.model,
            "messages": req.messages,
            "temperature": req.temperature.unwrap_or(self.config.temperature),
            "stream": false,
        });
        if let Some(n) = req.max_tokens {
            body["max_tokens"] = json!(n);
        }
        if req.json_mode {
            body["response_format"] = json!({"type": "json_object"});
        }
        body
    }

    /// One HTTP exchange. `Ok(Err(..))` carries a retryable failure and an
    /// optional `Retry-After` delay.
    fn attempt(
        &self,
        url: &str,
        payload: &str,
        key: Option<&str>,
    ) -> Result<Result<CompletionResponse, (LlmError, Option<Duration>)>, LlmError> {
        let mut request = self
            .agent
            .post(url)
            .header("Content-Type", "application/json")
            .header("Accept", "application/json");
        if let Some(k) = key {
            request = request.header("Authorization", &format!("Bearer {k}"));
        }
        let mut response = match request.send(payload) {
            Ok(r) => r,
            Err(e) => {
                let msg = redact(&e.to_string(), key);
                return Ok(Err((LlmError::Transport(msg), None)));
            }
        };
        let status = response.status().as_u16();
        let retry_after = response
            .headers()
            .get("retry-after")
            .and_then(|v| v.to_str().ok())
            .and_then(|v| v.trim().parse::<u64>().ok())
            .map(|s| Duration::from_secs(s.min(60)));
        let text = match response.body_mut().read_to_string() {
            Ok(t) => t,
            Err(e) => {
                let msg = redact(&e.to_string(), key);
                return Ok(Err((LlmError::Transport(msg), None)));
            }
        };
        if (200..300).contains(&status) {
            return parse_completion(&text, &self.config.model).map(Ok);
        }
        let err = LlmError::Http {
            status,
            body: truncate(&redact(&text, key), MAX_ERROR_BODY),
        };
        if status == 429 || status >= 500 {
            Ok(Err((err, retry_after)))
        } else {
            Err(err)
        }
    }
}

impl LlmClient for OpenAiCompatClient {
    fn complete(&self, req: &CompletionRequest) -> Result<CompletionResponse, LlmError> {
        let key = self.api_key()?;
        let url = format!(
            "{}/chat/completions",
            self.config.base_url.trim_end_matches('/')
        );
        let payload = self.body(req).to_string();
        let attempts = self.config.max_retries.saturating_add(1);
        let mut last = None;
        for attempt in 0..attempts {
            match self.attempt(&url, &payload, key.as_deref())? {
                Ok(resp) => return Ok(resp),
                Err((err, retry_after)) => {
                    last = Some(err);
                    if attempt + 1 < attempts {
                        let backoff = retry_after.unwrap_or_else(|| {
                            let factor = 1u64 << attempt.min(6);
                            Duration::from_millis(
                                self.config
                                    .retry_backoff_ms
                                    .saturating_mul(factor)
                                    .min(30_000),
                            )
                        });
                        (self.sleeper)(backoff);
                    }
                }
            }
        }
        Err(LlmError::RetriesExhausted {
            attempts,
            last: Box::new(last.unwrap_or(LlmError::Transport("no attempt made".into()))),
        })
    }
}

fn parse_completion(text: &str, fallback_model: &str) -> Result<CompletionResponse, LlmError> {
    let v: Value = serde_json::from_str(text)
        .map_err(|e| LlmError::Decode(format!("response is not JSON: {e}")))?;
    let choice = v
        .get("choices")
        .and_then(|c| c.get(0))
        .ok_or_else(|| LlmError::Decode("missing choices[0]".into()))?;
    let content = choice
        .get("message")
        .and_then(|m| m.get("content"))
        .and_then(Value::as_str)
        .ok_or_else(|| LlmError::Decode("missing choices[0].message.content".into()))?;
    let usage = v.get("usage").and_then(|u| {
        Some(Usage {
            prompt_tokens: u.get("prompt_tokens")?.as_u64()?,
            completion_tokens: u.get("completion_tokens")?.as_u64()?,
        })
    });
    Ok(CompletionResponse {
        content: content.to_string(),
        model: v
            .get("model")
            .and_then(Value::as_str)
            .unwrap_or(fallback_model)
            .to_string(),
        finish_reason: choice
            .get("finish_reason")
            .and_then(Value::as_str)
            .map(String::from),
        usage,
    })
}

/// Scrubs `secret` and any `Bearer <token>` from `text`.
pub fn redact(text: &str, secret: Option<&str>) -> String {
    let mut out = match secret {
        Some(s) if !s.is_empty() => text.replace(s, "[REDACTED]"),
        _ => text.to_string(),
    };
    let mut search_from = 0;
    while let Some(pos) = out[search_from..].find("Bearer ") {
        let start = search_from + pos + "Bearer ".len();
        let end = out[start..]
            .find(|c: char| c.is_whitespace() || c == '"' || c == '\'' || c == ',')
            .map_or(out.len(), |i| start + i);
        if out[start..end] != *"[REDACTED]" {
            out.replace_range(start..end, "[REDACTED]");
        }
        search_from = start + "[REDACTED]".len();
    }
    out
}

fn truncate(s: &str, max: usize) -> String {
    if s.len() <= max {
        return s.to_string();
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}…", &s[..end])
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::sync::mpsc;
    use std::time::Instant;

    const SECRET: &str = "sk-test-SUPERSECRET-0123456789";

    fn secret_env(name: &str) -> Option<String> {
        (name == "WIREPROOF_TEST_KEY").then(|| SECRET.to_string())
    }
    fn no_env(_: &str) -> Option<String> {
        None
    }
    fn no_sleep(_: Duration) {}

    #[derive(Debug, Clone)]
    struct Captured {
        request_line: String,
        headers: Vec<(String, String)>,
        body: String,
    }

    impl Captured {
        fn header(&self, name: &str) -> Option<&str> {
            self.headers
                .iter()
                .find(|(k, _)| k.eq_ignore_ascii_case(name))
                .map(|(_, v)| v.as_str())
        }
    }

    struct Scripted {
        status: u16,
        extra_headers: Vec<(&'static str, String)>,
        body: String,
    }

    fn ok_body(content: &str) -> String {
        json!({
            "id": "cmpl-1",
            "model": "mock-model",
            "choices": [{"index": 0, "finish_reason": "stop",
                          "message": {"role": "assistant", "content": content}}],
            "usage": {"prompt_tokens": 11, "completion_tokens": 7}
        })
        .to_string()
    }

    /// Loopback HTTP/1.1 server answering scripted responses, one per connection.
    fn serve(script: Vec<Scripted>) -> (String, mpsc::Receiver<Vec<Captured>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut captured = Vec::new();
            let deadline = Instant::now() + Duration::from_secs(20);
            for item in script {
                let stream = loop {
                    match listener.accept() {
                        Ok((s, _)) => break Some(s),
                        Err(_) if Instant::now() < deadline => {
                            thread::sleep(Duration::from_millis(2))
                        }
                        Err(_) => break None,
                    }
                };
                let Some(stream) = stream else { break };
                stream.set_nonblocking(false).unwrap();
                captured.push(handle(stream, &item));
            }
            let _ = tx.send(captured);
        });
        (format!("http://{addr}/v1"), rx)
    }

    fn handle(mut stream: TcpStream, item: &Scripted) -> Captured {
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut request_line = String::new();
        reader.read_line(&mut request_line).unwrap();
        let mut headers = Vec::new();
        loop {
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            let line = line.trim_end();
            if line.is_empty() {
                break;
            }
            if let Some((k, v)) = line.split_once(':') {
                headers.push((k.trim().to_string(), v.trim().to_string()));
            }
        }
        let len: usize = headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case("content-length"))
            .map_or(0, |(_, v)| v.parse().unwrap());
        let mut body = vec![0u8; len];
        reader.read_exact(&mut body).unwrap();
        let reason = match item.status {
            200 => "OK",
            429 => "Too Many Requests",
            500 => "Internal Server Error",
            _ => "Status",
        };
        let mut resp = format!(
            "HTTP/1.1 {} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n",
            item.status,
            item.body.len()
        );
        for (k, v) in &item.extra_headers {
            resp.push_str(&format!("{k}: {v}\r\n"));
        }
        resp.push_str("\r\n");
        resp.push_str(&item.body);
        stream.write_all(resp.as_bytes()).unwrap();
        stream.flush().unwrap();
        Captured {
            request_line: request_line.trim_end().to_string(),
            headers,
            body: String::from_utf8(body).unwrap(),
        }
    }

    fn config(base: &str, key_env: &str) -> OpenAiCompatConfig {
        OpenAiCompatConfig {
            api_key_env: key_env.into(),
            max_retries: 3,
            retry_backoff_ms: 1,
            timeout_secs: 10,
            ..OpenAiCompatConfig::local(base, "mock-model")
        }
    }

    #[test]
    fn completes_against_loopback_server_with_bearer_key() {
        let (base, rx) = serve(vec![Scripted {
            status: 200,
            extra_headers: vec![],
            body: ok_body("  exact h"),
        }]);
        let client = OpenAiCompatClient::new(config(&base, "WIREPROOF_TEST_KEY"))
            .unwrap()
            .with_env_lookup(secret_env)
            .with_sleeper(no_sleep);
        let mut req = CompletionRequest::new("sys", "fix it");
        req.max_tokens = Some(64);
        req.json_mode = true;
        let resp = client.complete(&req).unwrap();
        assert_eq!(resp.content, "  exact h");
        assert_eq!(resp.model, "mock-model");
        assert_eq!(resp.finish_reason.as_deref(), Some("stop"));
        assert_eq!(resp.usage.unwrap().completion_tokens, 7);
        let reqs = rx.recv().unwrap();
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].request_line, "POST /v1/chat/completions HTTP/1.1");
        assert_eq!(
            reqs[0].header("authorization"),
            Some(format!("Bearer {SECRET}").as_str())
        );
        let body: Value = serde_json::from_str(&reqs[0].body).unwrap();
        assert_eq!(body["model"], "mock-model");
        assert_eq!(body["max_tokens"], 64);
        assert_eq!(body["response_format"]["type"], "json_object");
        assert_eq!(body["messages"][1]["content"], "fix it");
    }

    #[test]
    fn retries_on_429_and_500_then_succeeds() {
        let (base, rx) = serve(vec![
            Scripted {
                status: 429,
                extra_headers: vec![("Retry-After", "0".into())],
                body: r#"{"error":"slow down"}"#.into(),
            },
            Scripted {
                status: 500,
                extra_headers: vec![],
                body: r#"{"error":"boom"}"#.into(),
            },
            Scripted {
                status: 200,
                extra_headers: vec![],
                body: ok_body("simp"),
            },
        ]);
        let client = OpenAiCompatClient::new(config(&base, ""))
            .unwrap()
            .with_env_lookup(no_env)
            .with_sleeper(no_sleep);
        let resp = client.complete(&CompletionRequest::new("s", "u")).unwrap();
        assert_eq!(resp.content, "simp");
        let reqs = rx.recv().unwrap();
        assert_eq!(reqs.len(), 3);
        // Keyless endpoint: no Authorization header at all.
        assert!(reqs.iter().all(|r| r.header("authorization").is_none()));
    }

    #[test]
    fn retry_budget_is_bounded_and_errors_are_redacted() {
        // The server echoes the credential back in its error body.
        let echo = format!(r#"{{"error":"bad gateway","echo":"Authorization: Bearer {SECRET}"}}"#);
        let (base, rx) = serve(
            (0..3)
                .map(|_| Scripted {
                    status: 503,
                    extra_headers: vec![],
                    body: echo.clone(),
                })
                .collect(),
        );
        let mut cfg = config(&base, "WIREPROOF_TEST_KEY");
        cfg.max_retries = 2;
        let client = OpenAiCompatClient::new(cfg)
            .unwrap()
            .with_env_lookup(secret_env)
            .with_sleeper(no_sleep);
        let err = client
            .complete(&CompletionRequest::new("s", "u"))
            .unwrap_err();
        let msg = err.to_string();
        assert!(
            matches!(err, LlmError::RetriesExhausted { attempts: 3, .. }),
            "{msg}"
        );
        assert!(!msg.contains(SECRET), "secret leaked: {msg}");
        assert!(msg.contains("[REDACTED]"));
        assert!(!format!("{err:?}").contains(SECRET));
        assert_eq!(rx.recv().unwrap().len(), 3);
    }

    #[test]
    fn client_errors_are_not_retried() {
        let (base, rx) = serve(vec![Scripted {
            status: 401,
            extra_headers: vec![],
            body: r#"{"error":"invalid key"}"#.into(),
        }]);
        let client = OpenAiCompatClient::new(config(&base, "WIREPROOF_TEST_KEY"))
            .unwrap()
            .with_env_lookup(secret_env)
            .with_sleeper(no_sleep);
        let err = client
            .complete(&CompletionRequest::new("s", "u"))
            .unwrap_err();
        assert!(matches!(err, LlmError::Http { status: 401, .. }), "{err}");
        assert_eq!(rx.recv().unwrap().len(), 1);
    }

    #[test]
    fn malformed_success_body_is_a_decode_error() {
        let (base, _rx) = serve(vec![Scripted {
            status: 200,
            extra_headers: vec![],
            body: r#"{"choices":[]}"#.into(),
        }]);
        let client = OpenAiCompatClient::new(config(&base, ""))
            .unwrap()
            .with_sleeper(no_sleep);
        assert!(matches!(
            client.complete(&CompletionRequest::new("s", "u")),
            Err(LlmError::Decode(_))
        ));
    }

    #[test]
    fn connection_refused_is_retried_then_reported() {
        let port = TcpListener::bind("127.0.0.1:0")
            .unwrap()
            .local_addr()
            .unwrap()
            .port();
        let mut cfg = config(&format!("http://127.0.0.1:{port}/v1"), "");
        cfg.max_retries = 1;
        let client = OpenAiCompatClient::new(cfg).unwrap().with_sleeper(no_sleep);
        let err = client
            .complete(&CompletionRequest::new("s", "u"))
            .unwrap_err();
        assert!(
            matches!(err, LlmError::RetriesExhausted { attempts: 2, .. }),
            "{err}"
        );
    }

    #[test]
    fn missing_key_is_reported_without_network() {
        let client =
            OpenAiCompatClient::new(config("http://127.0.0.1:9/v1", "WIREPROOF_UNSET_KEY"))
                .unwrap()
                .with_env_lookup(no_env);
        assert!(matches!(
            client.complete(&CompletionRequest::new("s", "u")),
            Err(LlmError::MissingApiKey(v)) if v == "WIREPROOF_UNSET_KEY"
        ));
    }

    #[test]
    fn config_validation_and_debug_redaction() {
        let mut cfg = OpenAiCompatConfig::local("https://user:pw@api.example.com/v1", "m");
        assert!(cfg.validate().is_err());
        let dbg = format!("{cfg:?}");
        assert!(!dbg.contains("pw") && !dbg.contains("user:"), "{dbg}");
        assert!(dbg.contains("[REDACTED]@api.example.com"));
        cfg.base_url = "https://api.example.com/v1?key=abc".into();
        assert!(cfg.validate().is_err());
        assert!(!format!("{cfg:?}").contains("abc"));
        cfg.base_url = "ftp://x".into();
        assert!(cfg.validate().is_err());
        cfg.base_url = "https://api.example.com/v1".into();
        cfg.api_key_env = "OPENAI_API_KEY".into();
        assert!(cfg.validate().is_ok());
        assert!(!cfg.is_loopback());
        let json = serde_json::to_string(&cfg).unwrap();
        assert!(json.contains("\"api_key_env\":\"OPENAI_API_KEY\""));
        let client = OpenAiCompatClient::new(cfg)
            .unwrap()
            .with_env_lookup(secret_env);
        assert!(!format!("{client:?}").contains(SECRET));
        assert!(OpenAiCompatConfig::local("http://127.0.0.1:8888/v1", "m").is_loopback());
        assert!(OpenAiCompatConfig::local("http://localhost/v1", "m").is_loopback());
        assert!(OpenAiCompatConfig::local("http://[::1]:80/v1", "m").is_loopback());
    }

    #[test]
    fn url_secrets_are_redacted_without_a_path() {
        for (url, want) in [
            (
                "https://api.example.com?api_key=sk-secret",
                "https://api.example.com?[REDACTED]",
            ),
            (
                "https://u:sk-secret@api.example.com?k=sk-secret",
                "https://[REDACTED]@api.example.com?[REDACTED]",
            ),
            (
                "https://api.example.com#access_token=sk-secret",
                "https://api.example.com#[REDACTED]",
            ),
            (
                "https://api.example.com/v1?k=sk-secret#sk-secret",
                "https://api.example.com/v1?[REDACTED]",
            ),
            ("https://api.example.com/v1", "https://api.example.com/v1"),
        ] {
            assert_eq!(redact_url(url), want, "{url}");
        }
        let mut cfg = OpenAiCompatConfig::local("https://api.example.com#sk-secret", "m");
        assert!(cfg.validate().is_err());
        assert!(!format!("{cfg:?}").contains("sk-secret"));
        cfg.base_url = "http://127.0.0.1#@evil.example/v1".into();
        assert!(cfg.validate().is_err());
        // A DNS name that merely starts with `127.` is not loopback.
        assert!(!OpenAiCompatConfig::local("http://127.evil.example/v1", "m").is_loopback());
        assert!(OpenAiCompatConfig::local("http://127.0.0.2:8080", "m").is_loopback());
    }

    #[test]
    fn redaction_scrubs_bearer_tokens() {
        let s = redact("Authorization: Bearer abc.def-123, other", None);
        assert_eq!(s, "Authorization: Bearer [REDACTED], other");
        let s = redact(&format!("x {SECRET} y Bearer {SECRET}"), Some(SECRET));
        assert!(!s.contains(SECRET));
        assert_eq!(truncate("ééé", 3), "é…");
    }
}
