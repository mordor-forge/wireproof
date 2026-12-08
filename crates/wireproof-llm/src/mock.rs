//! Deterministic scripted LLM double for offline tests.

use std::collections::VecDeque;
use std::sync::Mutex;

use crate::client::{CompletionRequest, CompletionResponse, LlmClient, LlmError};

/// One scripted reply.
#[derive(Debug)]
pub enum MockReply {
    /// Return this assistant text.
    Content(String),
    /// Fail with this error.
    Error(LlmError),
}

/// Returns queued replies in order and records every request it receives.
#[derive(Debug, Default)]
pub struct ScriptedMockClient {
    replies: Mutex<VecDeque<MockReply>>,
    requests: Mutex<Vec<CompletionRequest>>,
    served: Mutex<usize>,
}

impl ScriptedMockClient {
    /// Queue of successful text replies.
    pub fn new<I, S>(replies: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        Self::with_replies(replies.into_iter().map(|s| MockReply::Content(s.into())))
    }

    /// Queue of arbitrary replies (including errors).
    pub fn with_replies(replies: impl IntoIterator<Item = MockReply>) -> Self {
        Self {
            replies: Mutex::new(replies.into_iter().collect()),
            ..Self::default()
        }
    }

    /// Requests received so far.
    pub fn requests(&self) -> Vec<CompletionRequest> {
        self.requests.lock().map(|r| r.clone()).unwrap_or_default()
    }

    /// Replies not yet consumed.
    pub fn remaining(&self) -> usize {
        self.replies.lock().map(|r| r.len()).unwrap_or(0)
    }
}

impl LlmClient for ScriptedMockClient {
    fn complete(&self, req: &CompletionRequest) -> Result<CompletionResponse, LlmError> {
        if let Ok(mut log) = self.requests.lock() {
            log.push(req.clone());
        }
        let next = self.replies.lock().ok().and_then(|mut q| q.pop_front());
        let mut served = self.served.lock().map_err(|_| LlmError::MockExhausted(0))?;
        match next {
            Some(MockReply::Content(content)) => {
                *served += 1;
                Ok(CompletionResponse {
                    content,
                    model: "scripted-mock".into(),
                    finish_reason: Some("stop".into()),
                    usage: None,
                })
            }
            Some(MockReply::Error(e)) => {
                *served += 1;
                Err(e)
            }
            None => Err(LlmError::MockExhausted(*served)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replays_in_order_and_records_requests() {
        let mock = ScriptedMockClient::with_replies([
            MockReply::Content("a".into()),
            MockReply::Error(LlmError::Transport("down".into())),
            MockReply::Content("b".into()),
        ]);
        let req = CompletionRequest::new("s", "u");
        assert_eq!(mock.complete(&req).unwrap().content, "a");
        assert!(matches!(mock.complete(&req), Err(LlmError::Transport(_))));
        assert_eq!(mock.complete(&req).unwrap().content, "b");
        assert!(matches!(
            mock.complete(&req),
            Err(LlmError::MockExhausted(3))
        ));
        assert_eq!(mock.requests().len(), 4);
        assert_eq!(mock.remaining(), 0);
    }
}
