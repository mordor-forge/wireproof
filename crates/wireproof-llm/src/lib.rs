//! # wireproof-llm
//!
//! Pluggable intelligence boundary for `wireproof`:
//!
//! * [`ingest`]: the [`DocumentIngestor`] trait with a plain-text reader and a
//!   user-configured extraction command (no extractor binary is hardcoded);
//! * [`client`]: the [`LlmClient`] trait and an OpenAI-compatible HTTP client
//!   (bounded retries, secrets read from the environment at call time only,
//!   redacted `Debug` / error output);
//! * [`mock`]: [`ScriptedMockClient`], a deterministic queued-response double;
//! * [`extract`]: structured JSON extraction of candidate law maps.
//!
//! Nothing here is required for the deterministic core to work.

pub mod client;
pub mod extract;
pub mod ingest;
pub mod mock;

pub use client::{
    ChatMessage, CompletionRequest, CompletionResponse, LlmClient, LlmError, OpenAiCompatClient,
    OpenAiCompatConfig, Role, Usage,
};
pub use extract::{ExtractionResult, extract_law_maps, parse_json_payload};
pub use ingest::{CommandIngestor, DocumentIngestor, DocumentText, IngestError, PlainTextIngestor};
pub use mock::{MockReply, ScriptedMockClient};
