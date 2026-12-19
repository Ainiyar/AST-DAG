//! Conservative equivalence for the complete, deduplicated native capture relation.
use super::*;

pub(super) fn tokens(mut bytes: &[u8]) -> Option<Vec<&[u8]>> {
    let mut result = Vec::new();
    while let Some(&first) = bytes.first() {
        if first.is_ascii_whitespace() || first == 0x0b {
            bytes = &bytes[1..];
            continue;
        }
        if first == b';' {
            bytes = &bytes[bytes.iter().position(|&b| b == b'\n').unwrap_or(bytes.len())..];
            continue;
        }
        let len = match first {
            b'"' => {
                let mut escaped = false;
                let mut end = None;
                for (i, &b) in bytes.iter().enumerate().skip(1) {
                    if b == b'"' && !escaped {
                        end = Some(i + 1);
                        break;
                    }
                    escaped = b == b'\\' && !escaped;
                }
                end?
            }
            b if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-') => {
                bytes.iter().position(|&b| {
                    !b.is_ascii_alphanumeric() && !matches!(b, b'_' | b'-' | b'.' | b'?' | b'!')
                }).unwrap_or(bytes.len())
            }
            b'(' | b')' | b'[' | b']' | b'@' | b'#' | b'.' | b'+' | b'*' | b'?' | b'!' | b':' => 1,
            _ => return None,
        };
        result.push(&bytes[..len]);
        bytes = &bytes[len..];
    }
    Some(result)
}

fn canonical<'a>(source: &'a str, language: &Language) -> Option<Vec<Vec<&'a [u8]>>> {
    let query = Query::new(language, source).ok()?;
    let bytes = source.as_bytes();
    let mut patterns = Vec::with_capacity(query.pattern_count());
    let mut end = 0;
    for pattern in 0..query.pattern_count() {
        // The service calls the Rust binding's `matches` directly. Text
        // predicates are evaluated per match. Other predicate and property
        // metadata has no client interpreter in this output contract.
        // Entire predicate and directive tokens still belong to the key.
        let first = query.start_byte_for_pattern(pattern);
        if !tokens(bytes.get(end..first)?)?.is_empty() { return None; }
        end = query.end_byte_for_pattern(pattern);
        patterns.push(tokens(bytes.get(first..end)?)?);
    }
    if !tokens(bytes.get(end..)?)?.is_empty() { return None; }
    // Query matches are projected to a set. Reordering independent patterns
    // preserves set membership when native matching completes.
    patterns.sort_unstable();
    Some(patterns)
}

pub(super) fn equivalent(old: &Path, new: &Path, language: &Language) -> bool {
    let Ok(old) = fs::read_to_string(old.with_extension("scm")) else { return false };
    let Ok(new) = fs::read_to_string(new.with_extension("scm")) else { return false };
    matches!((canonical(&old, language), canonical(&new, language)),
        (Some(old), Some(new)) if old == new)
}
