//! Append-only content-addressed registry.
//!
//! Layout:
//!
//! ```text
//! <root>/index.jsonl            one IndexEntry per line, append-only
//! <root>/objects/<sha256>.json  canonical JSON bytes whose SHA-256 is the file name
//! ```
//!
//! Every read re-hashes the object bytes and re-canonicalizes the decoded value,
//! so corrupted or tampered blobs are rejected instead of silently trusted.

use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::canonical::{self, is_sha256_hex, sha256_hex};
use crate::error::CoreError;
use crate::graph::{Composition, LawMap};
use crate::receipts::{NumericCheckReceipt, ProofCertificate};

/// Kind of a stored object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObjectKind {
    /// [`LawMap`].
    LawMap,
    /// [`Composition`].
    Composition,
    /// [`ProofCertificate`].
    ProofCertificate,
    /// [`NumericCheckReceipt`].
    NumericCheckReceipt,
}

/// A type that can be stored in the registry.
pub trait RegistryObject: Serialize + DeserializeOwned {
    /// Object kind recorded in the index.
    const KIND: ObjectKind;
    /// Logical id recorded in the index (not necessarily unique).
    fn object_id(&self) -> String;
}

impl RegistryObject for LawMap {
    const KIND: ObjectKind = ObjectKind::LawMap;
    fn object_id(&self) -> String {
        self.id.clone()
    }
}

impl RegistryObject for Composition {
    const KIND: ObjectKind = ObjectKind::Composition;
    fn object_id(&self) -> String {
        self.id.clone()
    }
}

impl RegistryObject for ProofCertificate {
    const KIND: ObjectKind = ObjectKind::ProofCertificate;
    fn object_id(&self) -> String {
        self.composition_id.clone()
    }
}

impl RegistryObject for NumericCheckReceipt {
    const KIND: ObjectKind = ObjectKind::NumericCheckReceipt;
    fn object_id(&self) -> String {
        self.check_id.clone()
    }
}

/// One line of `index.jsonl`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndexEntry {
    /// 0-based position in the index.
    pub seq: u64,
    /// Object kind.
    pub kind: ObjectKind,
    /// Logical id.
    pub id: String,
    /// SHA-256 of the canonical object bytes.
    pub digest: String,
}

/// Result of [`Registry::verify`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyReport {
    /// Index entries checked.
    pub entries: usize,
    /// Problems found (empty when the registry is intact).
    pub problems: Vec<String>,
}

/// Handle to a registry directory.
#[derive(Debug, Clone)]
pub struct Registry {
    root: PathBuf,
}

const INDEX: &str = "index.jsonl";
const OBJECTS: &str = "objects";

impl Registry {
    /// Creates the registry layout if missing and returns a handle.
    pub fn open_or_init(root: impl Into<PathBuf>) -> Result<Self, CoreError> {
        let root = root.into();
        let objects = root.join(OBJECTS);
        fs::create_dir_all(&objects).map_err(|e| CoreError::io(&objects, e))?;
        let index = root.join(INDEX);
        if !index.exists() {
            fs::write(&index, b"").map_err(|e| CoreError::io(&index, e))?;
        }
        Ok(Self { root })
    }

    /// Opens an existing registry (fails if the layout is missing).
    pub fn open(root: impl Into<PathBuf>) -> Result<Self, CoreError> {
        let root = root.into();
        if !Self::is_registry(&root) {
            return Err(CoreError::NotFound(format!(
                "{} is not a registry (missing {INDEX} or {OBJECTS}/)",
                root.display()
            )));
        }
        Ok(Self { root })
    }

    /// Whether `dir` looks like a registry.
    pub fn is_registry(dir: &Path) -> bool {
        dir.join(INDEX).is_file() && dir.join(OBJECTS).is_dir()
    }

    /// Root directory.
    pub fn root(&self) -> &Path {
        &self.root
    }

    fn object_path(&self, digest: &str) -> Result<PathBuf, CoreError> {
        if !is_sha256_hex(digest) {
            return Err(CoreError::Integrity(format!(
                "`{digest}` is not a sha256 hex digest"
            )));
        }
        Ok(self.root.join(OBJECTS).join(format!("{digest}.json")))
    }

    /// Stores `obj` (idempotent) and returns its index entry.
    pub fn put<T: RegistryObject>(&self, obj: &T) -> Result<IndexEntry, CoreError> {
        let bytes = canonical::to_canonical_json(obj)?;
        let digest = sha256_hex(bytes.as_bytes());
        let path = self.object_path(&digest)?;
        if path.exists() {
            let existing = fs::read(&path).map_err(|e| CoreError::io(&path, e))?;
            if existing != bytes.as_bytes() {
                return Err(CoreError::Integrity(format!(
                    "object {digest} exists on disk with different bytes (tampered?)"
                )));
            }
        } else {
            let tmp = path.with_extension("json.tmp");
            fs::write(&tmp, bytes.as_bytes()).map_err(|e| CoreError::io(&tmp, e))?;
            fs::rename(&tmp, &path).map_err(|e| CoreError::io(&path, e))?;
        }

        let entries = self.entries()?;
        if let Some(e) = entries
            .iter()
            .find(|e| e.kind == T::KIND && e.digest == digest)
        {
            return Ok(e.clone());
        }
        let entry = IndexEntry {
            seq: entries.len() as u64,
            kind: T::KIND,
            id: obj.object_id(),
            digest,
        };
        let line =
            serde_json::to_string(&entry).map_err(|e| CoreError::Serialization(e.to_string()))?;
        let index = self.root.join(INDEX);
        let mut f = OpenOptions::new()
            .append(true)
            .open(&index)
            .map_err(|e| CoreError::io(&index, e))?;
        writeln!(f, "{line}").map_err(|e| CoreError::io(&index, e))?;
        f.sync_all().map_err(|e| CoreError::io(&index, e))?;
        Ok(entry)
    }

    /// Parses `index.jsonl`, checking sequence numbers and digest syntax.
    pub fn entries(&self) -> Result<Vec<IndexEntry>, CoreError> {
        let index = self.root.join(INDEX);
        let text = fs::read_to_string(&index).map_err(|e| CoreError::io(&index, e))?;
        let mut out = Vec::new();
        for (n, line) in text.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let entry: IndexEntry = serde_json::from_str(line)
                .map_err(|e| CoreError::Integrity(format!("{INDEX} line {}: {e}", n + 1)))?;
            if entry.seq != out.len() as u64 {
                return Err(CoreError::Integrity(format!(
                    "{INDEX} line {}: expected seq {}, found {}",
                    n + 1,
                    out.len(),
                    entry.seq
                )));
            }
            if !is_sha256_hex(&entry.digest) {
                return Err(CoreError::Integrity(format!(
                    "{INDEX} line {}: malformed digest",
                    n + 1
                )));
            }
            out.push(entry);
        }
        Ok(out)
    }

    /// Reads and verifies an object by digest. The digest must be indexed with kind `T::KIND`.
    pub fn get<T: RegistryObject>(&self, digest: &str) -> Result<T, CoreError> {
        let path = self.object_path(digest)?;
        if !self
            .entries()?
            .iter()
            .any(|e| e.digest == digest && e.kind == T::KIND)
        {
            return Err(CoreError::NotFound(format!(
                "no {:?} with digest {digest} in the index",
                T::KIND
            )));
        }
        let bytes = fs::read(&path).map_err(|e| CoreError::io(&path, e))?;
        let actual = sha256_hex(&bytes);
        if actual != digest {
            return Err(CoreError::Integrity(format!(
                "object {digest} hashes to {actual}: corrupted or tampered"
            )));
        }
        let value: T = serde_json::from_slice(&bytes)
            .map_err(|e| CoreError::Integrity(format!("object {digest} does not decode: {e}")))?;
        if canonical::to_canonical_json(&value)?.as_bytes() != bytes.as_slice() {
            return Err(CoreError::Integrity(format!(
                "object {digest} is not in canonical form"
            )));
        }
        Ok(value)
    }

    /// All objects of type `T`, in index order.
    pub fn list<T: RegistryObject>(&self) -> Result<Vec<(IndexEntry, T)>, CoreError> {
        self.entries()?
            .into_iter()
            .filter(|e| e.kind == T::KIND)
            .map(|e| {
                let obj = self.get::<T>(&e.digest)?;
                Ok((e, obj))
            })
            .collect()
    }

    /// Most recently indexed object of type `T` with logical id `id`.
    pub fn latest<T: RegistryObject>(
        &self,
        id: &str,
    ) -> Result<Option<(IndexEntry, T)>, CoreError> {
        let Some(entry) = self
            .entries()?
            .into_iter()
            .rfind(|e| e.kind == T::KIND && e.id == id)
        else {
            return Ok(None);
        };
        let obj = self.get::<T>(&entry.digest)?;
        Ok(Some((entry, obj)))
    }

    /// Re-hashes every indexed object and reports problems.
    pub fn verify(&self) -> Result<VerifyReport, CoreError> {
        let entries = self.entries()?;
        let mut problems = Vec::new();
        for e in &entries {
            let res = match e.kind {
                ObjectKind::LawMap => self.get::<LawMap>(&e.digest).map(drop),
                ObjectKind::Composition => self.get::<Composition>(&e.digest).map(drop),
                ObjectKind::ProofCertificate => self.get::<ProofCertificate>(&e.digest).map(drop),
                ObjectKind::NumericCheckReceipt => {
                    self.get::<NumericCheckReceipt>(&e.digest).map(drop)
                }
            };
            if let Err(err) = res {
                problems.push(format!("seq {} ({:?} {}): {err}", e.seq, e.kind, e.id));
            }
        }
        Ok(VerifyReport {
            entries: entries.len(),
            problems,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::tests::beam;

    #[test]
    fn put_get_roundtrip_and_idempotence() {
        let dir = tempfile::tempdir().unwrap();
        let reg = Registry::open_or_init(dir.path()).unwrap();
        let comp = beam();
        let e1 = reg.put(&comp).unwrap();
        assert_eq!(e1.digest, comp.content_digest());
        assert_eq!(e1.seq, 0);
        let e2 = reg.put(&comp).unwrap();
        assert_eq!(e1, e2);
        let map = comp.maps["beam_rigidity"].clone();
        let e3 = reg.put(&map).unwrap();
        assert_eq!(e3.seq, 1);
        assert_eq!(e3.digest, map.content_digest());
        let back: Composition = reg.get(&e1.digest).unwrap();
        assert_eq!(back, comp);
        assert_eq!(reg.list::<LawMap>().unwrap().len(), 1);
        assert_eq!(reg.latest::<Composition>("beam").unwrap().unwrap().1, comp);
        assert!(reg.latest::<Composition>("missing").unwrap().is_none());
        assert!(reg.verify().unwrap().problems.is_empty());
        // Kind confusion is refused.
        assert!(matches!(
            reg.get::<LawMap>(&e1.digest),
            Err(CoreError::NotFound(_))
        ));
    }

    #[test]
    fn tampered_object_is_detected() {
        let dir = tempfile::tempdir().unwrap();
        let reg = Registry::open_or_init(dir.path()).unwrap();
        let comp = beam();
        let e = reg.put(&comp).unwrap();
        let path = dir
            .path()
            .join("objects")
            .join(format!("{}.json", e.digest));
        let text = fs::read_to_string(&path).unwrap();
        fs::write(&path, text.replace("\"beam\"", "\"evil\"")).unwrap();
        let err = reg.get::<Composition>(&e.digest).unwrap_err();
        assert!(matches!(err, CoreError::Integrity(_)), "{err}");
        assert_eq!(reg.verify().unwrap().problems.len(), 1);
        // Re-putting the genuine object does not silently overwrite the tampered blob.
        assert!(matches!(reg.put(&comp), Err(CoreError::Integrity(_))));
    }

    #[test]
    fn non_canonical_bytes_are_rejected() {
        let dir = tempfile::tempdir().unwrap();
        let reg = Registry::open_or_init(dir.path()).unwrap();
        let comp = beam();
        let pretty = serde_json::to_string_pretty(&comp).unwrap();
        let digest = sha256_hex(pretty.as_bytes());
        fs::write(
            dir.path().join("objects").join(format!("{digest}.json")),
            &pretty,
        )
        .unwrap();
        let line = serde_json::to_string(&IndexEntry {
            seq: 0,
            kind: ObjectKind::Composition,
            id: "beam".into(),
            digest: digest.clone(),
        })
        .unwrap();
        fs::write(dir.path().join(INDEX), format!("{line}\n")).unwrap();
        let err = reg.get::<Composition>(&digest).unwrap_err();
        assert!(err.to_string().contains("canonical"), "{err}");
    }

    #[test]
    fn corrupted_index_and_path_traversal_are_rejected() {
        let dir = tempfile::tempdir().unwrap();
        let reg = Registry::open_or_init(dir.path()).unwrap();
        reg.put(&beam()).unwrap();
        assert!(matches!(
            reg.get::<Composition>("../../etc/passwd"),
            Err(CoreError::Integrity(_))
        ));
        let idx = dir.path().join(INDEX);
        let mut text = fs::read_to_string(&idx).unwrap();
        text.push_str("{\"seq\":5,\"kind\":\"composition\",\"id\":\"x\",\"digest\":\"00\"}\n");
        fs::write(&idx, text).unwrap();
        assert!(matches!(reg.entries(), Err(CoreError::Integrity(_))));
        fs::write(&idx, "not json\n").unwrap();
        assert!(matches!(reg.entries(), Err(CoreError::Integrity(_))));
    }

    #[test]
    fn open_requires_layout() {
        let dir = tempfile::tempdir().unwrap();
        assert!(Registry::open(dir.path()).is_err());
        Registry::open_or_init(dir.path()).unwrap();
        assert!(Registry::open(dir.path()).is_ok());
    }
}
