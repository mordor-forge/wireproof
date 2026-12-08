//! Canonical JSON serialization and SHA-256 content digests.
//!
//! Canonical form: UTF-8 JSON, no insignificant whitespace, object keys sorted
//! lexicographically (by Unicode scalar sequence, i.e. byte order for UTF-8)
//! at every nesting level, numbers printed by `serde_json` (shortest
//! round-trip representation). The sort is performed explicitly so the result
//! does not depend on whether `serde_json`'s `preserve_order` feature is
//! enabled anywhere in the dependency graph.

use std::fmt::Write as _;

use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::error::CoreError;

/// Lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        // Writing into a String cannot fail.
        let _ = write!(out, "{byte:02x}");
    }
    out
}

/// Lowercase hex SHA-256 of everything `reader` yields, streamed in chunks so
/// that large inputs are never held in memory.
pub fn sha256_hex_reader<R: std::io::Read>(mut reader: R) -> std::io::Result<String> {
    let mut hasher = Sha256::new();
    std::io::copy(&mut reader, &mut hasher)?;
    let mut out = String::with_capacity(64);
    for byte in hasher.finalize() {
        // Writing into a String cannot fail.
        let _ = write!(out, "{byte:02x}");
    }
    Ok(out)
}

/// Returns true when `s` is a 64-character lowercase hex SHA-256 digest.
pub fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Serializes `value` to canonical JSON (sorted keys, compact).
pub fn to_canonical_json<T: Serialize + ?Sized>(value: &T) -> Result<String, CoreError> {
    let value = serde_json::to_value(value).map_err(|e| CoreError::Serialization(e.to_string()))?;
    Ok(canonicalize_value(&value))
}

/// Canonical JSON text of an already-built [`Value`].
pub fn canonicalize_value(value: &Value) -> String {
    let mut out = String::new();
    write_canonical(value, &mut out);
    out
}

/// SHA-256 hex digest of the canonical JSON form of `value`.
pub fn content_digest<T: Serialize + ?Sized>(value: &T) -> Result<String, CoreError> {
    Ok(sha256_hex(to_canonical_json(value)?.as_bytes()))
}

fn write_canonical(value: &Value, out: &mut String) {
    match value {
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (i, key) in keys.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(key.clone()).to_string());
                out.push(':');
                write_canonical(&map[key], out);
            }
            out.push('}');
        }
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canonical(item, out);
            }
            out.push(']');
        }
        scalar => out.push_str(&scalar.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn streamed_digest_matches_the_in_memory_digest() {
        let data = vec![7u8; 100_000];
        assert_eq!(sha256_hex_reader(&data[..]).unwrap(), sha256_hex(&data));
        assert_eq!(sha256_hex_reader(&b""[..]).unwrap(), sha256_hex(b""));
    }

    #[test]
    fn sha256_known_vector() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert!(is_sha256_hex(&sha256_hex(b"")));
        assert!(!is_sha256_hex("../etc/passwd"));
        assert!(!is_sha256_hex(&"A".repeat(64)));
    }

    #[test]
    fn canonical_json_sorts_keys_recursively() {
        let a = json!({"b": 1, "a": {"z": [3, {"y": 1, "x": 2}], "c": "s"}});
        assert_eq!(
            canonicalize_value(&a),
            r#"{"a":{"c":"s","z":[3,{"x":2,"y":1}]},"b":1}"#
        );
    }

    #[test]
    fn digest_independent_of_key_insertion_order() {
        let mut m1 = serde_json::Map::new();
        m1.insert("k1".into(), json!(1.5));
        m1.insert("k2".into(), json!("v"));
        let mut m2 = serde_json::Map::new();
        m2.insert("k2".into(), json!("v"));
        m2.insert("k1".into(), json!(1.5));
        assert_eq!(
            content_digest(&Value::Object(m1)).unwrap(),
            content_digest(&Value::Object(m2)).unwrap()
        );
    }

    #[test]
    fn strings_are_escaped() {
        let v = json!({"q\"k": "line\nbreak"});
        assert_eq!(canonicalize_value(&v), r#"{"q\"k":"line\nbreak"}"#);
    }
}
