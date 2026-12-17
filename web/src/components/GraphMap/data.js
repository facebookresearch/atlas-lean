/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// The map's data files, as scripts/refresh-graph-map.py writes them into static/graph-map/<commit>/: index.json as
// it is, every other file gzipped, as GitHub Pages stores them. Static hosts serve a .gz file as it is
// stored, so it is inflated here. Each result's page link goes to the wiki when the wiki has the page (the refresh
// lists those in wiki-pages.json), else to the page on GitHub at the data's commit.

const TIMEOUT_MS = 30000;

// The bytes of a stored file as text, inflating them when they are gzip.
export async function text(response) {
  const bytes = await response.arrayBuffer();
  const head = new Uint8Array(bytes.slice(0, 2));
  if (head[0] !== 0x1f || head[1] !== 0x8b) return new TextDecoder().decode(bytes);
  return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).text();
}

// The map's loader: loadJSON(name), a Promise of a data file's JSON, by its name under the data folder.
// base: the data folder's URL; wikiHref(id) and githubHref(id): a result's page in the wiki, and on GitHub; split:
// the files stored in pieces (search.json.gz as search.0.json.gz, search.1.json.gz, ..., each a gzipped slice of its
// JSON), by name, with their number of pieces (the internal copy's pin, which keeps every file under 5 MiB).
export default function graphData({ base, wikiHref, githubHref, split = {} }) {
  const read = async (name) => {
    const stored = name === 'index.json' ? name : `${name}.gz`;
    const signal = AbortSignal.timeout ? AbortSignal.timeout(TIMEOUT_MS) : undefined;
    const get = async (file) => {
      const response = await fetch(new URL(file, base), { signal });
      if (!response.ok) throw new Error(`HTTP ${response.status} for ${name}`);
      return response;
    };
    if (!split[stored]) return JSON.parse(await text(await get(stored)));
    const stem = stored.replace(/\.json\.gz$/, '');
    const pieces = await Promise.all(Array.from({ length: split[stored] }, (_, at) => get(`${stem}.${at}.json.gz`).then(text)));
    return JSON.parse(pieces.join(''));
  };
  // The results with a page in the wiki, by folder.
  let pages = null;
  const wikiPages = () => {
    pages =
      pages ||
      read('wiki-pages.json').then(
        (data) => new Set(Object.entries(data.folders || {}).flatMap(([folder, names]) => names.map((name) => `${folder}/${name}`))),
        () => new Set(),
      );
    return pages;
  };
  return async function loadJSON(name) {
    const [json, wiki] = await Promise.all([read(name), name === 'index.json' ? null : wikiPages()]);
    Object.values(json.parts || {}).forEach((part) =>
      (part.results || []).forEach((row) => {
        if (row.route) row.route = wiki.has(row.id) ? wikiHref(row.id) : githubHref(row.id);
      }),
    );
    return json;
  };
}
