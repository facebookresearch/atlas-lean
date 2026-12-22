/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Typo-tolerant matching of typed words against a list of short texts (titles), for search boxes that match as the
// reader types (as in the Graph page's prototype): case and accents do not count, the words can come in any
// order, and each typed word matches a word of the text exactly, as its start, inside it (3 letters or more), as an
// abbreviation (2 to 4 letters, in order, the same first letter: "thm"), or with a typo: 1 edit for 4 to 7 letters, 2
// for 8 or more (the site search's budget, engine.mjs), the start of a longer word with the same first letter
// included. Built once over the texts; each
// query then looks at the vocabulary, not the texts.
import { editDistance, words } from './text.mjs';

export const EXACT = 1;
export const PREFIX = 2;
export const INSIDE = 3;
export const ABBREV = 4;
export const FUZZY = 5;

const budget = (term) => (term.length >= 8 ? 2 : term.length >= 4 ? 1 : 0);

// The index: each distinct word, the texts it is in, and the words in order for prefixes.
export function wordIndex(texts) {
  const ids = new Map();
  const vocab = [];
  const postings = [];
  texts.forEach((text, row) => {
    for (const word of words(text)) {
      let id = ids.get(word);
      if (id === undefined) {
        id = vocab.length;
        ids.set(word, id);
        vocab.push(word);
        postings.push([]);
      }
      const list = postings[id];
      if (list[list.length - 1] !== row) list.push(row);
    }
  });
  const sorted = vocab.map((_, i) => i).sort((a, b) => (vocab[a] < vocab[b] ? -1 : vocab[a] > vocab[b] ? 1 : 0));
  // Words by length and by first letter, for abbreviation and typo candidates.
  const byLength = [];
  const byFirst = new Map();
  vocab.forEach((word, i) => {
    (byLength[word.length] = byLength[word.length] || []).push(i);
    if (!byFirst.has(word[0])) byFirst.set(word[0], []);
    byFirst.get(word[0]).push(i);
  });
  return { ids, vocab, postings, sorted, byLength, byFirst };
}

// Whether `term`'s letters come in `word` in order, starting with its first letter.
function abbreviates(term, word) {
  if (term[0] !== word[0]) return false;
  let i = 1;
  for (let j = 1; j < word.length && i < term.length; j += 1) if (word[j] === term[i]) i += 1;
  return i === term.length;
}

// The index's words a typed word matches, each with how: EXACT, PREFIX, INSIDE, ABBREV or FUZZY.
function variants(index, term) {
  const found = new Map();
  const exact = index.ids.get(term);
  if (exact !== undefined) found.set(exact, EXACT);
  const { sorted, vocab } = index;
  let lo = 0;
  let hi = sorted.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (vocab[sorted[mid]] < term) lo = mid + 1;
    else hi = mid;
  }
  for (let k = lo; k < sorted.length && vocab[sorted[k]].startsWith(term); k += 1) {
    if (!found.has(sorted[k])) found.set(sorted[k], PREFIX);
  }
  if (term.length >= 3) {
    vocab.forEach((word, id) => {
      if (!found.has(id) && word.includes(term)) found.set(id, INSIDE);
    });
  }
  const sameFirst = index.byFirst.get(term[0]) || [];
  if (term.length >= 2 && term.length <= 4) {
    for (const id of sameFirst) if (!found.has(id) && abbreviates(term, vocab[id])) found.set(id, ABBREV);
  }
  const max = budget(term);
  if (max) {
    for (let len = term.length - max; len <= term.length + max; len += 1) {
      for (const id of index.byLength[len] || []) {
        if (!found.has(id) && editDistance(term, vocab[id], max) <= max) found.set(id, FUZZY);
      }
    }
    for (const id of sameFirst) {
      const word = vocab[id];
      if (!found.has(id) && word.length > term.length && editDistance(term, word.slice(0, term.length), max) <= max) found.set(id, FUZZY);
    }
  }
  return found;
}

// The texts that match every typed word, each with its worst match (EXACT … FUZZY) and the sum of its words' matches
// (`totals`, lower is better), and the index's words that matched, for highlighting.
export function match(index, query) {
  const terms = [...new Set(words(query))];
  const matched = new Set();
  const totals = new Map();
  if (!terms.length) return { rows: new Map(), totals, matched, terms };
  const perTerm = terms.map((term) => {
    const rows = new Map();
    for (const [id, tier] of variants(index, term)) {
      matched.add(index.vocab[id]);
      for (const row of index.postings[id]) {
        const was = rows.get(row);
        if (was === undefined || tier < was) rows.set(row, tier);
      }
    }
    return rows;
  });
  perTerm.sort((a, b) => a.size - b.size);
  const rows = new Map();
  for (const [row, tier] of perTerm[0]) {
    let worst = tier;
    let total = tier;
    let every = true;
    for (let k = 1; k < perTerm.length && every; k += 1) {
      const other = perTerm[k].get(row);
      if (other === undefined) every = false;
      else {
        total += other;
        if (other > worst) worst = other;
      }
    }
    if (every) {
      rows.set(row, worst);
      totals.set(row, total);
    }
  }
  return { rows, totals, matched, terms };
}

// A text cut into pieces, each [piece, matched], for marking the matched words.
export function highlight(text, matched) {
  const pieces = [];
  const re = /[\p{L}\p{N}]+/gu;
  let last = 0;
  let m;
  while ((m = re.exec(text))) {
    const hit = words(m[0]).some((w) => matched.has(w));
    if (!hit) continue;
    if (m.index > last) pieces.push([text.slice(last, m.index), false]);
    pieces.push([m[0], true]);
    last = m.index + m[0].length;
  }
  if (last < text.length) pieces.push([text.slice(last), false]);
  return pieces;
}
