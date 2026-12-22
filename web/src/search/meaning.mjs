/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Matching by meaning, for the big goals: the small static embeddings of the first search
// preview (embed.mjs, wordpiece.mjs and static/search-preview/, from the ATLAS search prototype). A query and each goal's title become vectors; similar meanings score high even
// without a shared word. The table is about 4 MB, so it loads only when the reader asks for it.
import { embedQuery, loadTable } from './embed.mjs';

// A host that takes binary files only gzipped may serve the table as a gzip stream: it is inflated below.
export const TABLE = 'search-preview/table.bin';
export const VOCAB = 'search-preview/vocab.json';

async function bytesOf(url) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(`${url}: ${res.status}`);
  const buffer = await res.arrayBuffer();
  const head = new Uint8Array(buffer, 0, 2);
  if (head[0] !== 0x1f || head[1] !== 0x8b) return buffer;
  const stream = new Blob([buffer]).stream().pipeThrough(new DecompressionStream('gzip'));
  return new Response(stream).arrayBuffer();
}

let table = null;

export function loadMeaning(siteRoot) {
  if (!table) {
    table = Promise.all([bytesOf(`${siteRoot}${TABLE}`), fetch(`${siteRoot}${VOCAB}`).then((r) => r.json())])
      .then(([weights, vocab]) => loadTable(weights, vocab));
    table.catch(() => {
      table = null;
    });
  }
  return table;
}

function dot(a, b) {
  let s = 0;
  for (let i = 0; i < a.length; i += 1) s += a[i] * b[i];
  return s;
}

// Similarity of the query to each item (0 when either has no known word), from item.meaningText.
export function meaningScores(items, query, loaded) {
  const q = embedQuery(query, loaded);
  if (!q) return new Map();
  const out = new Map();
  for (const item of items) {
    if (item.meaning === undefined) item.meaning = embedQuery(item.meaningText, loaded);
    if (item.meaning) out.set(item, dot(q, item.meaning));
  }
  return out;
}
