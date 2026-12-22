/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The site's search: one index (static/search/, built by scripts/build_search_index.py) and one
// engine that every search box uses. It reads the small manifest first, then only the shards a
// query needs: the word-index shards of the words typed, the shard of a Lean name prefix, and the
// display shards of the documents it shows. See README.md for the files and the ranking.
import { analyse, editDistance, nameParts, words } from './text.mjs';

const cache = new Map();

// Fetches a JSON file, inflating it when the server sends the gzip bytes as they are (the
// .json.gz files carry no Content-Encoding). Resolves to null when the file is missing: Static
// Docs answers a missing path with the site's 404 page, which is not JSON.
export function loadJson(url) {
  if (!cache.has(url)) {
    const request = fetch(url).then(async (res) => {
      if (!res.ok) return null;
      let bytes = new Uint8Array(await res.arrayBuffer());
      if (bytes[0] === 0x1f && bytes[1] === 0x8b) {
        const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
        bytes = new Uint8Array(await new Response(stream).arrayBuffer());
      }
      try {
        return JSON.parse(new TextDecoder().decode(bytes));
      } catch {
        return null;
      }
    });
    request.catch(() => cache.delete(url));
    cache.set(url, request);
  }
  return cache.get(url);
}

// The last index in the sorted `starts` whose key is <= `key`.
function shardOf(starts, key, at = (s) => s) {
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (at(starts[mid]) <= key) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

const keyOf = (s) => s.toLowerCase();

// The order of graph documents (build_search_index.py, graph_documents): by folder path, a folder's
// own document before what it holds, then by name.
function graphKey(folder, slug) {
  return [folder.split('/'), Boolean(slug), slug];
}
function compareGraph([a, aIn, aSlug], [b, bIn, bSlug]) {
  for (let i = 0; i < Math.min(a.length, b.length); i++) {
    if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  }
  if (a.length !== b.length) return a.length - b.length;
  if (aIn !== bIn) return aIn ? 1 : -1;
  return aSlug === bSlug ? 0 : aSlug < bSlug ? -1 : 1;
}
// Postings carry how many words a document's title or Lean name has: shorter ones rank first.
const LENGTH = [1, 0.9, 0.78, 0.66];
// How many near misspellings a word brings in, the most used first.
const NEAR = 8;
// A misspelling's weight: below the least a word's own form counts anywhere (a body match, 0.35, in a long field,
// 0.66), so a document with the word itself always ranks above one with only a misspelling of it.
const FUZZY = 0.2;

export class Engine {
  constructor(base) {
    this.base = base;
    this.manifest = null;
  }

  async ready() {
    if (!this.manifest) {
      this.manifest = await loadJson(`${this.base}manifest.json`);
      if (!this.manifest) throw new Error('search index unavailable');
      const m = this.manifest;
      this.stop = new Set(m.words.stop);
      this.total = m.graph.count + m.lean.count;
      this.libraries = m.libraries;
    }
    return this.manifest;
  }

  goals() {
    return loadJson(`${this.base}goals.json.gz`).then((data) => {
      if (!data) throw new Error('goals unavailable');
      return data.goals.map(([title, c, label, field, node, lean, weight]) => ({
        kind: 'goal',
        title,
        collection: data.collections[c],
        label,
        field,
        node,
        lean,
        ...(weight === undefined ? {} : { weight }),
      }));
    });
  }

  vocabulary() {
    return loadJson(`${this.base}vocab.json.gz`).then((data) => data?.words || []);
  }

  wordShard(n) {
    return loadJson(`${this.base}w/${n}.json.gz`).then((shard) => {
      if (shard && !shard.index) {
        shard.index = new Map(shard.tokens.map((t, i) => [t, i]));
      }
      return shard;
    });
  }

  // Every token that answers `term`: itself, its plural or singular, the words it begins (when
  // it is the word being typed) and near misspellings, which always rank below the others
  // (scoreWords), as on the Graph page.
  async variants(term, prefix) {
    const starts = this.manifest.words.starts;
    const forms = new Set([term]);
    if (term.length > 3 && term.endsWith('s') && !term.endsWith('ss')) forms.add(term.slice(0, -1));
    if (term.length > 2 && !term.endsWith('s')) forms.add(`${term}s`);
    const found = new Map();
    const shards = new Set([...forms].map((f) => shardOf(starts, f)));
    if (prefix && term.length >= 2) shards.add(shardOf(starts, term));
    const loaded = await Promise.all([...shards].map((n) => this.wordShard(n)));
    for (const shard of loaded) {
      if (!shard) continue;
      for (const f of forms) {
        const i = shard.index.get(f);
        if (i !== undefined) found.set(f, { postings: shard.postings[i], weight: f === term ? 1 : 0.9 });
      }
    }
    if (prefix && term.length >= 2) {
      const n = shardOf(starts, term);
      const more = [n];
      // A prefix can run on into the next shard.
      if (n + 1 < starts.length && starts[n + 1].startsWith(term)) more.push(n + 1);
      const extra = [];
      for (const shard of await Promise.all(more.map((k) => this.wordShard(k)))) {
        if (!shard) continue;
        shard.tokens.forEach((t, i) => {
          if (t !== term && t.startsWith(term) && !found.has(t)) extra.push([t, shard.postings[i]]);
        });
      }
      // The most used words first: they are what a prefix most likely means.
      extra.sort((a, b) => b[1].length - a[1].length);
      for (const [t, postings] of extra.slice(0, 16)) found.set(t, { postings, weight: term.length >= 4 ? 0.75 : 0.5 });
    }
    if (term.length >= 4) {
      // Near misspellings, among the most used words (most used first).
      const max = term.length >= 8 ? 2 : 1;
      const vocab = await this.vocabulary();
      const near = [];
      for (const t of vocab) {
        if (t !== term && !found.has(t) && editDistance(term, t, max) <= max) near.push(t);
        if (near.length === NEAR) break;
      }
      const shardsNear = await Promise.all(near.map((t) => this.wordShard(shardOf(starts, t))));
      near.forEach((t, k) => {
        const i = shardsNear[k]?.index.get(t);
        if (i !== undefined) found.set(t, { postings: shardsNear[k].postings[i], weight: FUZZY, fuzzy: true });
      });
    }
    return found;
  }

  // Scores documents from the word index. Each term counts once per document, by its best
  // variant; a word in a title or a Lean name counts more than one in a docstring or a statement.
  async scoreWords(q, accept) {
    // [token, weight, counts]: a term that does not count is a bonus (the name a pattern would
    // give), and a document without it still has every word.
    const terms = [
      ...q.terms.map((t) => [t, 1, true]),
      ...q.symbols.map((t) => [t, 0.6, true]),
      ...q.parts.map((t) => [t, 1.2, true]),
      ...(q.guess ? [[q.guess, 2, false]] : []),
    ];
    if (!terms.length) return { scores: new Map(), matched: new Map(), fuzzy: [] };
    const prefixOf = (t) => (q.name ? q.parts.includes(t) && t.endsWith('_') : t === q.last);
    const lookups = await Promise.all(terms.map(([t]) => this.variants(t, prefixOf(t))));
    const scores = new Map();
    const matched = new Map();
    const fuzzy = new Set();
    lookups.forEach((found, k) => {
      const [, termWeight, counts] = terms[k];
      const best = new Map();
      // A misspelling counts less than any of the term's own words: it weighs at most as the most
      // common of them, when the term has any (and FUZZY keeps it below them wherever they appear).
      // The note names misspellings only for a term that has none.
      const idfOf = (postings) => Math.log(1 + this.total / postings.length);
      const own = [...found.values()].filter((v) => !v.fuzzy).map((v) => idfOf(v.postings));
      const ceiling = own.length ? Math.min(...own) : Infinity;
      for (const [token, { postings, weight, fuzzy: isFuzzy }] of found) {
        if (isFuzzy && !own.length) fuzzy.add(token);
        const idf = isFuzzy ? Math.min(idfOf(postings), ceiling) : idfOf(postings);
        let value = 0;
        for (const delta of postings) {
          value += delta;
          const doc = Math.floor(value / 32);
          if (!accept(doc, (value >> 3) & 3)) continue;
          const s = weight * idf * termWeight * (value & 1 ? 1 : 0.35) * LENGTH[(value >> 1) & 3];
          if (s > (best.get(doc) || 0)) best.set(doc, s);
        }
      }
      for (const [doc, s] of best) {
        if (!counts && !scores.has(doc)) continue;
        scores.set(doc, (scores.get(doc) || 0) + s);
        if (counts) matched.set(doc, (matched.get(doc) || 0) + 1);
      }
    });
    // Documents with every term first; when none has them all, those with the most.
    const n = terms.filter((t) => t[2]).length;
    let most = 0;
    for (const c of matched.values()) most = Math.max(most, c);
    for (const [doc, s] of scores) {
      const c = matched.get(doc);
      if (c < most && most === n) scores.delete(doc);
      else scores.set(doc, s * (c / n) ** 2);
    }
    return { scores, matched, fuzzy: [...fuzzy], partial: most > 0 && most < n };
  }

  leanShard(n) {
    return loadJson(`${this.base}l/${n}.json.gz`);
  }

  graphShard(n) {
    return loadJson(`${this.base}g/${n}.json.gz`);
  }

  // Lean declarations whose name starts with `prefix` (any case), from the one or two shards
  // where that prefix sorts: [{ doc, name }].
  async namePrefix(prefix) {
    const { starts } = this.manifest.lean;
    const key = keyOf(prefix);
    const n = shardOf(starts, key, (s) => s[0]);
    const which = [n];
    if (n + 1 < starts.length && starts[n + 1][0].startsWith(key)) which.push(n + 1);
    const out = [];
    for (const k of which) {
      const shard = await this.leanShard(k);
      if (!shard) continue;
      shard.docs.forEach((row, i) => {
        if (keyOf(row[0]).startsWith(key)) out.push({ doc: shard.start + i, name: row[0], lib: row[1] });
      });
    }
    return out;
  }

  // The graph record (topic or result) with this node id, or null. Finds its shard by bisection on
  // each shard's first document.
  async node(id) {
    const m = await this.ready();
    const first = async (n) => {
      const shard = await this.graphShard(n);
      return graphKey(shard.folders[shard.docs[0][0]][0], shard.docs[0][1]);
    };
    const cut = id.lastIndexOf('/');
    for (const key of [graphKey(id, ''), graphKey(id.slice(0, Math.max(cut, 0)), id.slice(cut + 1))]) {
      let lo = 0;
      let hi = m.graph.starts.length - 1;
      while (lo < hi) {
        const mid = (lo + hi + 1) >> 1;
        if (compareGraph(await first(mid), key) <= 0) lo = mid;
        else hi = mid - 1;
      }
      const shard = await this.graphShard(lo);
      const i = shard.docs.findIndex((row) => compareGraph(graphKey(shard.folders[row[0]][0], row[1]), key) === 0);
      if (i >= 0) return this.graphRecord(shard.docs[i], shard, shard.start + i);
    }
    return null;
  }

  // Display records for document numbers, reading each display shard once.
  async records(docs) {
    const m = this.manifest;
    const byShard = new Map();
    for (const doc of docs) {
      const lean = doc >= m.lean.offset;
      const n = lean ? shardOf(m.lean.starts, doc, (s) => s[1]) : shardOf(m.graph.starts, doc);
      const key = `${lean ? 'l' : 'g'}${n}`;
      if (!byShard.has(key)) byShard.set(key, { lean, n, docs: [] });
      byShard.get(key).docs.push(doc);
    }
    const out = new Map();
    await Promise.all([...byShard.values()].map(async ({ lean, n, docs: list }) => {
      const shard = await (lean ? this.leanShard(n) : this.graphShard(n));
      if (!shard) return;
      for (const doc of list) {
        const row = shard.docs[doc - shard.start];
        if (row) out.set(doc, lean ? this.declRecord(row, shard, doc) : this.graphRecord(row, shard, doc));
      }
    }));
    return out;
  }

  graphRecord(row, shard, doc) {
    const [folder, folderTitle] = shard.folders[row[0]];
    if (!row[1]) return { kind: 'topic', doc, id: folder, title: row[2], field: folder.split('/')[0] };
    const m = this.manifest;
    return {
      kind: 'result',
      doc,
      id: folder ? `${folder}/${row[1]}` : row[1],
      folder,
      folderTitle,
      title: row[2],
      status: row[3] >= 0 ? m.statuses[row[3]] : null,
      caption: row[4] >= 0 ? m.captions[row[4]] : null,
      lean: row[5] || null,
      field: folder.split('/')[0],
    };
  }

  declRecord(row, shard, doc) {
    const m = this.manifest;
    const [name, lib, kind, status, sig = '', docstring = '', file = -1, line = 0, node = '', title = ''] = row;
    return {
      kind: 'decl',
      doc,
      name,
      library: m.libraries[lib],
      declKind: kind >= 0 ? m.kinds[kind] : null,
      status: status >= 0 ? m.statuses[status] : null,
      sig,
      docstring,
      file: file >= 0 ? shard.files[file] : null,
      line,
      node: node ? (shard.folders[node[0]] ? `${shard.folders[node[0]]}/${node[1]}` : node[1]) : null,
      title,
    };
  }

  // Searches graph documents (scope 'graph'), Lean declarations ('lean') or both ('all'), and
  // returns ranked display records: { graph: [...], lean: [...], totals, query }.
  // `libraries`: the Lean libraries to keep (ids from the manifest), or null for all of them.
  // `boost(record)`: a factor for a record's score, for a section's own idea of relevance.
  async search(query, { scope = 'all', graphLimit = 8, leanLimit = 8, libraries = null, boost = null } = {}) {
    await this.ready();
    const m = this.manifest;
    const q = analyse(query, this.stop);
    const isLean = (doc) => doc >= m.lean.offset;
    const keep = libraries ? new Set(libraries.map((id) => m.libraries.findIndex((l) => l.id === id))) : null;
    const accept = (doc, lib) => {
      if (isLean(doc)) return scope !== 'graph' && (!keep || keep.has(lib));
      return scope !== 'lean';
    };
    const { scores, matched, fuzzy, partial } = await this.scoreWords(q, accept);

    // A Lean name, or one word: also look the name up by prefix.
    const exact = new Set();
    if (scope !== 'graph' && q.raw && !q.raw.includes(' ') && !q.pattern && q.raw.length >= 2) {
      const hits = await this.namePrefix(q.raw);
      const top = Math.max(1, ...scores.values());
      for (const { doc, name, lib } of hits.slice(0, 400)) {
        if (keep && !keep.has(lib)) continue;
        const same = name === q.raw;
        const sameCase = name.toLowerCase() === q.raw.toLowerCase();
        if (same || sameCase) exact.add(doc);
        const bonus = same ? 4 : sameCase ? 3 : 1.4 + 1 / (1 + name.length - q.raw.length);
        scores.set(doc, Math.max(scores.get(doc) || 0, top * bonus));
      }
    }

    const ranked = [...scores.entries()].sort((a, b) => b[1] - a[1] || a[0] - b[0]);
    const graphDocs = [];
    const leanDocs = [];
    // Read a few more than are shown: the final order also looks at the titles.
    const graphWant = Math.ceil(graphLimit * 1.5) + 2;
    const leanWant = Math.ceil(leanLimit * 1.5) + 2;
    for (const [doc] of ranked) {
      if (isLean(doc)) {
        if (leanDocs.length < leanWant) leanDocs.push(doc);
      } else if (graphDocs.length < graphWant) graphDocs.push(doc);
      if (graphDocs.length >= graphWant && leanDocs.length >= leanWant) break;
    }
    const records = await this.records([...graphDocs, ...leanDocs]);
    const exactTitle = (title) => words(title).join(' ') === q.terms.join(' ');
    const final = (doc, base) => {
      const r = records.get(doc);
      let s = base;
      if (r && (r.kind === 'topic' || r.kind === 'result') && q.terms.length && exactTitle(r.title)) s *= 1.6;
      if (r && r.kind === 'decl' && r.status === 'deprecated') s *= 0.6;
      if (r && boost) s *= boost(r);
      return s;
    };
    const order = (list) => list
      .map((doc) => [doc, final(doc, scores.get(doc))])
      .filter(([doc]) => records.has(doc))
      .sort((a, b) => b[1] - a[1] || a[0] - b[0])
      .map(([doc]) => records.get(doc));
    const leanRecords = order(leanDocs);
    let graphTotal = 0;
    let leanTotal = 0;
    for (const doc of scores.keys()) {
      if (isLean(doc)) leanTotal += 1;
      else graphTotal += 1;
    }
    return {
      query: q,
      fuzzy,
      partial,
      exact: [...exact],
      matched,
      graph: order(graphDocs).slice(0, graphLimit),
      lean: leanRecords.slice(0, leanLimit),
      totals: { graph: graphTotal, lean: leanTotal },
    };
  }
}

const engines = new Map();

export function engineFor(base) {
  if (!engines.has(base)) engines.set(base, new Engine(base));
  return engines.get(base);
}

// Local search over a small list (big goals, papers, hand-picked problems): each item has `text`
// (what to match); returns the items ranked, best first.
export function searchList(items, query, stop, { strict = false, scores = false } = {}) {
  const q = analyse(query, stop);
  const terms = [...q.terms, ...q.symbols];
  if (!terms.length) return [];
  for (const item of items) {
    if (!item.tokens) {
      item.tokens = new Set(words(item.text));
      item.titleTokens = new Set(words(item.title));
      item.vocab = [...item.tokens];
    }
  }
  const has = (item, t) => item.tokens.has(t) || (t === q.last && t.length >= 2 && item.vocab.some((w) => w.startsWith(t)));
  // A near spelling counts only for a word that no item has.
  const near = strict ? new Set() : new Set(terms.filter((t) => t.length >= 4 && !items.some((item) => has(item, t))));
  const scored = [];
  for (const item of items) {
    let score = 0;
    let hits = 0;
    for (const t of terms) {
      let s = 0;
      if (item.tokens.has(t)) s = 1;
      else if (has(item, t)) s = 0.75;
      else if (near.has(t) && item.vocab.some((w) => editDistance(t, w, t.length >= 8 ? 2 : 1) <= (t.length >= 8 ? 2 : 1))) s = 0.5;
      if (s && item.titleTokens.has(t)) s *= 1.5;
      if (s) hits += 1;
      score += s;
    }
    if (hits) scored.push([item, score * (hits / terms.length) ** 2, hits]);
  }
  const most = Math.max(0, ...scored.map((x) => x[2]));
  return scored
    .filter((x) => x[2] === most || (!strict && most < terms.length))
    .filter((x) => !strict || x[2] === terms.length)
    .sort((a, b) => b[1] - a[1])
    .map(([item, score]) => (scores ? [item, score] : item));
}

export { nameParts };
