/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Words for matching, split the same way as scripts/build_search_index.py splits them when it
// builds the index: camelCase and snake_case apart, accents dropped, lower case.
export function words(text) {
  return String(text ?? '')
    .replace(/([\p{Ll}\d])(\p{Lu})/gu, '$1 $2')
    .normalize('NFKD')
    .replace(/\p{M}/gu, '')
    .toLowerCase()
    .match(/[\p{L}\p{N}]+/gu) || [];
}

// The dotted parts of a Lean name, lower case (`Nat.Prime.two_le` -> nat, prime, two_le).
export function nameParts(name) {
  return String(name ?? '')
    .normalize('NFKD')
    .replace(/\p{M}/gu, '')
    .toLowerCase()
    .split('.')
    .map((part) => part.replace(/[^\p{L}\p{N}_']/gu, ''))
    .filter(Boolean);
}

// Lean notation, and the words Mathlib's naming convention uses for it (`a + b ≤ c` -> add, le).
const SYMBOLS = [
  ['⁻¹', 'inv'], ['∑', 'sum'], ['∏', 'prod'], ['∫', 'integral'], ['√', 'sqrt'], ['∣', 'dvd'],
  ['‖', 'norm'], ['•', 'smul'], ['∘', 'comp'], ['≤', 'le'], ['≥', 'ge'], ['≠', 'ne'], ['∈', 'mem'],
  ['∉', 'mem'], ['⊆', 'subset'], ['⊂', 'ssubset'], ['∩', 'inter'], ['∪', 'union'], ['↔', 'iff'],
  ['¬', 'not'], ['∃', 'exists'], ['⊔', 'sup'], ['⊓', 'inf'], ['⊤', 'top'], ['⊥', 'bot'],
  ['∅', 'empty'], ['π', 'pi'], ['!', 'factorial'], ['^', 'pow'], ['+', 'add'], ['*', 'mul'],
  ['/', 'div'], ['<', 'lt'], ['>', 'gt'],
];

const LEAN_NAME = /^[\p{L}_][\p{L}\p{N}_'!?₀-₉ₐ-ₜᵢ-ᵪ]*(\.[\p{L}\p{N}_'!?₀-₉ₐ-ₜᵢ-ᵪ]+)*\.?$/u;
const PATTERN = /[→↔∀∃∑∏∫√∣‖≤≥≠∈∉⊆⊂∩∪⁻¹•∘⊔⊓=<>+*^]|\s:\s|\?\w/u;

// What a query asks for: a Lean name (`Nat.Prime`, `two_le`), a statement pattern
// (`∑ i ∈ range n, i`), or plain words. `terms` are the words to look up in the index.
export function analyse(query, stop) {
  const raw = String(query ?? '').trim().replace(/\s+/g, ' ');
  // One token with a dot, an underscore, a prime or a camelCase hump; a plain capitalised word
  // (`Sidon`) stays a word.
  const name = !raw.includes(' ') && LEAN_NAME.test(raw) && (/[._']/.test(raw) || /\p{Ll}\p{Lu}/u.test(raw));
  const pattern = !name && PATTERN.test(raw);
  let text = raw;
  const symbols = [];
  // `∈` in a big operator's binder (`∑ i ∈ s, f i`) is not membership.
  const bigOperator = /[∑∏⋃⋂]/u.test(raw);
  if (pattern) {
    for (const [sym, word] of SYMBOLS) {
      if (bigOperator && sym === '∈') {
        text = text.split(sym).join(' ');
        continue;
      }
      if (text.includes(sym)) {
        symbols.push(word);
        text = text.split(sym).join(' ');
      }
    }
  }
  const all = words(text).filter((w) => !stop.has(w));
  // In a pattern, one-letter words are variables; Lean names keep every part.
  const terms = [...new Set(pattern ? all.filter((w) => w.length > 1 && !/^\d+$/.test(w)) : all)];
  const parts = name ? nameParts(raw).filter((p) => /[_']/.test(p)) : [];
  // Mathlib names a lemma after its statement (`√x ≤ √y` is `sqrt_le_sqrt`): a pattern also looks
  // for the name its words and symbols would give, in order, without namespaces and variables.
  let guess = null;
  if (pattern) {
    let seq = raw.replace(/[\p{L}_][\p{L}\p{N}_']*\.(?=[\p{L}_])/gu, '');
    for (const [sym, word] of SYMBOLS) seq = seq.split(sym).join(bigOperator && sym === '∈' ? ' ' : ` ${word} `);
    const order = words(seq).filter((w) => w.length > 1 && !/^\d+$/.test(w) && !stop.has(w));
    if (order.length >= 2) guess = order.join('_');
  }
  return {
    raw,
    name,
    pattern,
    terms,
    symbols: [...new Set(symbols)].filter((w) => !terms.includes(w)),
    parts,
    guess,
    // The word being typed is matched by prefix too.
    last: raw && !pattern && !/\s$/.test(String(query)) ? all[all.length - 1] : null,
  };
}

// Edit distance with swaps of neighbours (optimal string alignment), bounded: `max + 1` as soon
// as it is over `max`.
export function editDistance(a, b, max) {
  if (Math.abs(a.length - b.length) > max) return max + 1;
  let older = null;
  let prev = Array.from({ length: b.length + 1 }, (_, j) => j);
  for (let i = 1; i <= a.length; i += 1) {
    const cur = [i];
    let best = i;
    for (let j = 1; j <= b.length; j += 1) {
      const cost = a[i - 1] === b[j - 1] ? 0 : 1;
      cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + cost);
      if (older && i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) {
        cur[j] = Math.min(cur[j], older[j - 2] + 1);
      }
      best = Math.min(best, cur[j]);
    }
    if (best > max) return max + 1;
    older = prev;
    prev = cur;
  }
  return prev[b.length];
}
