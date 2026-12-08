//! A conservative Lean 4 lexer: enough of the surface syntax to strip line
//! (`--`) and nested block (`/- … -/`) comments, skip string / char literals,
//! and split the rest into identifier, number, symbol and `#command` tokens
//! with exact source positions.
//!
//! It never needs to *understand* Lean; it only needs both the expected and
//! the candidate source to be tokenized identically, and to never mistake
//! code for a comment or a comment for code.

use std::fmt;

/// Token category.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    /// Identifier (possibly dotted / «quoted»).
    Ident,
    /// Numeric literal.
    Number,
    /// String literal (including raw strings).
    Str,
    /// Character literal.
    Char,
    /// Punctuation / operator.
    Symbol,
    /// `#eval`, `#print`, … (hash followed by a name).
    HashCommand,
}

/// A token with its source position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    /// Category.
    pub kind: TokenKind,
    /// Exact source text.
    pub text: String,
    /// Byte offset of the first character.
    pub start: usize,
    /// Byte offset one past the last character.
    pub end: usize,
    /// 1-based line.
    pub line: u32,
    /// 0-based column (characters).
    pub col: u32,
    /// Whitespace or a comment separates this token from the previous one.
    pub space_before: bool,
}

/// Lexing failures (treated as lock violations by callers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LexError {
    /// `/-` without matching `-/`.
    UnterminatedComment {
        /// Line of the opener.
        line: u32,
    },
    /// String literal without closing quote.
    UnterminatedString {
        /// Line of the opener.
        line: u32,
    },
    /// `«` without `»`.
    UnterminatedQuotedName {
        /// Line of the opener.
        line: u32,
    },
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnterminatedComment { line } => {
                write!(f, "unterminated block comment opened on line {line}")
            }
            Self::UnterminatedString { line } => {
                write!(f, "unterminated string literal opened on line {line}")
            }
            Self::UnterminatedQuotedName { line } => {
                write!(f, "unterminated «quoted name» opened on line {line}")
            }
        }
    }
}

/// Multi-character symbols, longest first (maximal munch).
const MULTI_SYMBOLS: &[&str] = &[
    "<;>", "...", "|>.", "<|>", ":=", "::", "=>", "<-", "->", "<=", ">=", "!=", "==", "&&", "||",
    "@[", "#[", "%[", "..", "++", "|>", "<|", "^^", "<$>", "<*>",
];

fn is_excluded_letter(c: char) -> bool {
    // Keyword symbols that Unicode classifies as letters.
    matches!(c, 'λ' | 'Π' | 'Σ')
}

fn is_ident_start(c: char) -> bool {
    (c.is_alphabetic() || c == '_') && !is_excluded_letter(c)
}

fn is_ident_rest(c: char) -> bool {
    (c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')) && !is_excluded_letter(c)
}

struct Cursor<'a> {
    src: &'a str,
    chars: Vec<(usize, char)>,
    i: usize,
    line: u32,
    col: u32,
}

impl Cursor<'_> {
    fn peek(&self, k: usize) -> Option<char> {
        self.chars.get(self.i + k).map(|(_, c)| *c)
    }
    fn offset(&self) -> usize {
        self.chars.get(self.i).map_or(self.src.len(), |(o, _)| *o)
    }
    fn bump(&mut self) -> Option<char> {
        let c = self.peek(0)?;
        self.i += 1;
        if c == '\n' {
            self.line += 1;
            self.col = 0;
        } else {
            self.col += 1;
        }
        Some(c)
    }
    fn starts_with(&self, s: &str) -> bool {
        self.src[self.offset()..].starts_with(s)
    }
}

/// Tokenizes `src`, dropping whitespace and comments.
pub fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    let mut cur = Cursor {
        src,
        chars: src.char_indices().collect(),
        i: 0,
        line: 1,
        col: 0,
    };
    let mut tokens = Vec::new();
    let mut space = false;
    while let Some(c) = cur.peek(0) {
        if c.is_whitespace() {
            cur.bump();
            space = true;
            continue;
        }
        if cur.starts_with("--") {
            while let Some(c) = cur.peek(0) {
                if c == '\n' {
                    break;
                }
                cur.bump();
            }
            space = true;
            continue;
        }
        if cur.starts_with("/-") {
            let line = cur.line;
            cur.bump();
            cur.bump();
            let mut depth = 1usize;
            while depth > 0 {
                if cur.starts_with("/-") {
                    cur.bump();
                    cur.bump();
                    depth += 1;
                } else if cur.starts_with("-/") {
                    cur.bump();
                    cur.bump();
                    depth -= 1;
                } else if cur.bump().is_none() {
                    return Err(LexError::UnterminatedComment { line });
                }
            }
            space = true;
            continue;
        }

        let (start, line, col) = (cur.offset(), cur.line, cur.col);
        let kind = lex_token(&mut cur, c, line)?;
        let end = cur.offset();
        tokens.push(Token {
            kind,
            text: src[start..end].to_string(),
            start,
            end,
            line,
            col,
            space_before: space,
        });
        space = false;
    }
    Ok(tokens)
}

fn lex_token(cur: &mut Cursor<'_>, c: char, line: u32) -> Result<TokenKind, LexError> {
    // Raw strings: r"…", r#"…"#.
    if c == 'r' && matches!(cur.peek(1), Some('"') | Some('#')) {
        let mut k = 1;
        while cur.peek(k) == Some('#') {
            k += 1;
        }
        if cur.peek(k) == Some('"') {
            let hashes = k - 1;
            for _ in 0..=k {
                cur.bump();
            }
            loop {
                match cur.bump() {
                    None => return Err(LexError::UnterminatedString { line }),
                    Some('"') if (0..hashes).all(|j| cur.peek(j) == Some('#')) => {
                        for _ in 0..hashes {
                            cur.bump();
                        }
                        return Ok(TokenKind::Str);
                    }
                    Some(_) => {}
                }
            }
        }
    }
    if c == '"' {
        cur.bump();
        loop {
            match cur.bump() {
                None => return Err(LexError::UnterminatedString { line }),
                Some('\\') => {
                    cur.bump();
                }
                Some('"') => return Ok(TokenKind::Str),
                Some(_) => {}
            }
        }
    }
    if c == '\'' {
        // Char literal 'x' or '\…'.
        if cur.peek(1) == Some('\\') {
            let mut k = 2;
            while let Some(ch) = cur.peek(k) {
                if ch == '\'' && k > 2 {
                    for _ in 0..=k {
                        cur.bump();
                    }
                    return Ok(TokenKind::Char);
                }
                if ch == '\n' || k > 12 {
                    break;
                }
                k += 1;
            }
        } else if cur.peek(2) == Some('\'') && cur.peek(1).is_some_and(|ch| ch != '\n') {
            for _ in 0..3 {
                cur.bump();
            }
            return Ok(TokenKind::Char);
        }
        cur.bump();
        return Ok(TokenKind::Symbol);
    }
    if is_ident_start(c) || c == '«' {
        lex_ident(cur, line)?;
        return Ok(TokenKind::Ident);
    }
    if c.is_ascii_digit() {
        lex_number(cur);
        return Ok(TokenKind::Number);
    }
    if c == '#' && cur.peek(1).is_some_and(is_ident_start) {
        cur.bump();
        lex_ident(cur, line)?;
        return Ok(TokenKind::HashCommand);
    }
    for sym in MULTI_SYMBOLS {
        if cur.starts_with(sym) {
            for _ in 0..sym.chars().count() {
                cur.bump();
            }
            return Ok(TokenKind::Symbol);
        }
    }
    cur.bump();
    Ok(TokenKind::Symbol)
}

fn lex_ident(cur: &mut Cursor<'_>, line: u32) -> Result<(), LexError> {
    loop {
        // One segment: «quoted» or plain.
        if cur.peek(0) == Some('«') {
            cur.bump();
            loop {
                match cur.bump() {
                    None => return Err(LexError::UnterminatedQuotedName { line }),
                    Some('»') => break,
                    Some(_) => {}
                }
            }
        } else {
            cur.bump();
            while cur.peek(0).is_some_and(is_ident_rest) {
                cur.bump();
            }
        }
        // Continue across `.` when followed by another segment or a digit (h.1).
        let continues = cur.peek(0) == Some('.')
            && cur
                .peek(1)
                .is_some_and(|n| is_ident_start(n) || n == '«' || n.is_ascii_digit());
        if !continues {
            return Ok(());
        }
        cur.bump();
        if cur.peek(0).is_some_and(|d| d.is_ascii_digit()) {
            while cur.peek(0).is_some_and(|d| d.is_ascii_digit()) {
                cur.bump();
            }
            if cur.peek(0) != Some('.') {
                return Ok(());
            }
            cur.bump();
            if !cur.peek(0).is_some_and(|n| is_ident_start(n) || n == '«') {
                return Ok(());
            }
        }
    }
}

fn lex_number(cur: &mut Cursor<'_>) {
    if cur.peek(0) == Some('0') && matches!(cur.peek(1), Some('x' | 'X' | 'b' | 'B' | 'o' | 'O')) {
        cur.bump();
        cur.bump();
        while cur
            .peek(0)
            .is_some_and(|c| c.is_ascii_hexdigit() || c == '_')
        {
            cur.bump();
        }
        return;
    }
    while cur.peek(0).is_some_and(|c| c.is_ascii_digit() || c == '_') {
        cur.bump();
    }
    if cur.peek(0) == Some('.') && cur.peek(1).is_some_and(|c| c.is_ascii_digit()) {
        cur.bump();
        while cur.peek(0).is_some_and(|c| c.is_ascii_digit()) {
            cur.bump();
        }
    }
    if matches!(cur.peek(0), Some('e' | 'E')) {
        let sign = usize::from(matches!(cur.peek(1), Some('+' | '-')));
        if cur.peek(1 + sign).is_some_and(|c| c.is_ascii_digit()) {
            for _ in 0..=sign {
                cur.bump();
            }
            while cur.peek(0).is_some_and(|c| c.is_ascii_digit()) {
                cur.bump();
            }
        }
    }
}

/// Renders tokens back to a whitespace-normalized string: a single space
/// wherever the source had whitespace or a comment between two tokens, and
/// nothing where the tokens were adjacent.
pub fn render(tokens: &[Token]) -> String {
    let mut out = String::new();
    for (i, t) in tokens.iter().enumerate() {
        if i > 0 && t.space_before {
            out.push(' ');
        }
        out.push_str(&t.text);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(src: &str) -> Vec<String> {
        lex(src).unwrap().into_iter().map(|t| t.text).collect()
    }

    #[test]
    fn strips_line_and_nested_block_comments() {
        let src = "theorem a -- sorry here\n/- outer /- inner sorry -/ still comment -/ : True := by trivial";
        assert_eq!(
            texts(src),
            vec!["theorem", "a", ":", "True", ":=", "by", "trivial"]
        );
        assert!(matches!(
            lex("/- open /- nested -/ never closed"),
            Err(LexError::UnterminatedComment { line: 1 })
        ));
        assert_eq!(texts("/-- doc -/ def x := 1"), vec!["def", "x", ":=", "1"]);
    }

    #[test]
    fn strings_hide_comment_markers_and_keywords() {
        let toks = lex(r##"def s := "-- not a comment /- nor this sorry" ++ r#"x"y"# "##).unwrap();
        let kinds: Vec<TokenKind> = toks.iter().map(|t| t.kind).collect();
        assert_eq!(
            kinds,
            vec![
                TokenKind::Ident,
                TokenKind::Ident,
                TokenKind::Symbol,
                TokenKind::Str,
                TokenKind::Symbol,
                TokenKind::Str
            ]
        );
        assert!(lex("def s := \"open").is_err());
        assert_eq!(texts(r#""a\"b" c"#), vec![r#""a\"b""#, "c"]);
    }

    #[test]
    fn identifiers_numbers_and_symbols() {
        assert_eq!(
            texts("Rat.mul_nonneg h' x₁ get! h.1 «sorry name».x 0.00005 1e-3 0xFF a:=b λ x => x"),
            vec![
                "Rat.mul_nonneg",
                "h'",
                "x₁",
                "get!",
                "h.1",
                "«sorry name».x",
                "0.00005",
                "1e-3",
                "0xFF",
                "a",
                ":=",
                "b",
                "λ",
                "x",
                "=>",
                "x"
            ]
        );
        assert_eq!(texts("#print axioms foo"), vec!["#print", "axioms", "foo"]);
        assert_eq!(texts("'a' 'b"), vec!["'a'", "'", "b"]);
        assert_eq!(texts(r"'\n' x"), vec![r"'\n'", "x"]);
    }

    #[test]
    fn positions_and_spacing() {
        let toks = lex("a  (b)\n  c").unwrap();
        assert_eq!((toks[0].line, toks[0].col), (1, 0));
        assert_eq!(
            (toks[1].line, toks[1].col, toks[1].space_before),
            (1, 3, true)
        );
        assert!(!toks[2].space_before);
        assert_eq!((toks[4].line, toks[4].col), (2, 2));
        assert_eq!(render(&toks), "a (b) c");
        assert_eq!(render(&lex("a/-x-/b").unwrap()), "a b");
        assert_eq!(render(&lex("f(x)").unwrap()), "f(x)");
        assert_ne!(
            render(&lex("xs[i]").unwrap()),
            render(&lex("xs [i]").unwrap())
        );
    }
}
