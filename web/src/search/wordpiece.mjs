/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Browser embedding code from the ATLAS search prototype.
/**
 * BERT WordPiece tokenization, query side.
 *
 * It must tokenize exactly as the model's own tokenizer does: if the two
 * disagree, the query vector is computed from different token rows, and
 * search quietly degrades — no error, no crash, just worse results.
 *
 * Implements the pipeline the model's tokenizer.json describes:
 *
 *   BertNormalizer(clean_text, handle_chinese_chars, strip_accents, lowercase)
 *   -> BertPreTokenizer
 *   -> WordPiece(prefix="##", max_input_chars_per_word=100)
 *
 * Three traps, all silent, all confirmed against that config:
 *
 *   1. The config has a TemplateProcessing post-processor wrapping input in
 *      [CLS] ... [SEP]. model2vec passes add_special_tokens=False, so it is
 *      NOT applied. Two stray rows in the mean would skew every vector.
 *   2. `strip_accents` is null, which reads like "off" but inherits from
 *      `lowercase` (true), so accents ARE stripped.
 *   3. A word the vocabulary cannot cover is dropped entirely — not mapped
 *      to [UNK]. Gibberish therefore yields an empty id list.
 *
 * Pure: no I/O, no node: imports, so it runs unchanged in the browser.
 */

export const CONTINUATION = "##";
export const MAX_INPUT_CHARS_PER_WORD = 100;

/** Build the piece -> id map from a parsed tokenizer.json. */
export function loadVocab(tokenizerJson) {
  return new Map(Object.entries(tokenizerJson.model.vocab));
}

const CONTROL = /\p{C}/u;
const MARK = /\p{M}/gu;
// BERT counts ASCII symbols as punctuation even where Unicode does not.
const ASCII_PUNCT = /[!-/:-@[-`{-~]/;
const UNICODE_PUNCT = /\p{P}/u;

function isControl(ch) {
  if (ch === "\t" || ch === "\n" || ch === "\r") return false;
  return CONTROL.test(ch);
}

function isPunctuation(ch) {
  return ASCII_PUNCT.test(ch) || UNICODE_PUNCT.test(ch);
}

function isChinese(code) {
  return (
    (code >= 0x4e00 && code <= 0x9fff) ||
    (code >= 0x3400 && code <= 0x4dbf) ||
    (code >= 0x20000 && code <= 0x2a6df) ||
    (code >= 0x2a700 && code <= 0x2b73f) ||
    (code >= 0x2b740 && code <= 0x2b81f) ||
    (code >= 0x2b820 && code <= 0x2ceaf) ||
    (code >= 0xf900 && code <= 0xfaff) ||
    (code >= 0x2f800 && code <= 0x2fa1f)
  );
}

/** BertNormalizer: clean, space out CJK, strip accents, lowercase. */
export function normalize(text) {
  let cleaned = "";
  for (const ch of String(text)) {
    if (ch === "\u0000" || ch === "\ufffd" || isControl(ch)) continue;
    cleaned += /\s/u.test(ch) ? " " : ch;
  }

  let spaced = "";
  for (const ch of cleaned) {
    spaced += isChinese(ch.codePointAt(0)) ? ` ${ch} ` : ch;
  }

  return spaced.toLowerCase().normalize("NFD").replace(MARK, "");
}

/**
 * BertPreTokenizer: split on whitespace, and split punctuation into its own
 * tokens rather than discarding it — the vocabulary has rows for it.
 */
export function basicTokenize(text) {
  const words = [];
  for (const chunk of normalize(text).split(/\s+/u)) {
    if (!chunk) continue;
    let current = "";
    for (const ch of chunk) {
      if (isPunctuation(ch)) {
        if (current) {
          words.push(current);
          current = "";
        }
        words.push(ch);
      } else {
        current += ch;
      }
    }
    if (current) words.push(current);
  }
  return words;
}

/**
 * Greedy longest-match-first subword split of one word.
 * Returns null when the word cannot be covered; the caller drops it.
 */
export function wordpiece(word, vocab, maxChars = MAX_INPUT_CHARS_PER_WORD) {
  const chars = [...word];
  if (chars.length === 0 || chars.length > maxChars) return null;

  const pieces = [];
  let start = 0;
  while (start < chars.length) {
    let end = chars.length;
    let found = null;
    while (start < end) {
      let candidate = chars.slice(start, end).join("");
      if (start > 0) candidate = CONTINUATION + candidate;
      if (vocab.has(candidate)) {
        found = candidate;
        break;
      }
      end -= 1;
    }
    if (found === null) return null;
    pieces.push(found);
    start = end;
  }
  return pieces;
}

/** Full pipeline to piece strings. May return an empty array. */
export function tokenizeToPieces(text, vocab) {
  const pieces = [];
  for (const word of basicTokenize(text)) {
    const found = wordpiece(word, vocab);
    if (found) pieces.push(...found);
  }
  return pieces;
}

/** Full pipeline to row ids. May return an empty array. */
export function tokenizeToIds(text, vocab) {
  return tokenizeToPieces(text, vocab).map((piece) => vocab.get(piece));
}
