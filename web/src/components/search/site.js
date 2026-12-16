/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import { useMemo } from 'react';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import snapshot from '@atlas/map-pin';

const encode = (id) => id.split('/').map(encodeURIComponent).join('/');
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/';

// Where search results link to, for this build of the site: a graph node's wiki page when the wiki
// snapshot has it, else its page on GitHub at the map's commit (the index's nodes come from the
// map); the map (#result=<id>, or ?result=<id> under the hash router, as the Explorer reads it);
// the Lean sources at the revisions the index was built from; and Mathlib's documentation (which
// also covers Lean core and Batteries). `manifest` is the index's manifest and `wikiIndex` the
// wiki snapshot's folders (static/wiki/index.json), once loaded.
export function useSearchSite(manifest, wikiIndex) {
  const { siteConfig } = useDocusaurusContext();
  const hashRouter = siteConfig.future?.experimental_router === 'hash';
  const { repo } = siteConfig.customFields;
  const base = useBaseUrl('/search/');
  return useMemo(() => {
    const fields = manifest?.fields || {};
    const leanFile = (record) => (record.file ? `${record.library.root}${record.file}` : null);
    // Whether the wiki snapshot has the node: as a folder, or as a page of its folder.
    const inWiki = (id, topic) => {
      const cut = id.lastIndexOf('/');
      const folder = topic !== false && Boolean(wikiIndex?.[id]);
      const page = !topic && Boolean(wikiIndex?.[id.slice(0, Math.max(cut, 0))]?.includes(id.slice(cut + 1)));
      return folder || page;
    };
    const github = (id, topic) => `${repo}/${topic ? 'tree' : 'blob'}/${snapshot.commit}/${snapshot.pages_root}/${encode(id)}${topic ? '' : '.md'}`;
    return {
      base,
      hashRouter,
      fields,
      areas: manifest?.areas || [],
      fieldTitle: (id) => fields[id] || null,
      folderTitle: (record) => (record.folder && record.folder !== record.field ? record.folderTitle || null : null),
      inWiki: (record) => inWiki(record.id, record.kind === 'topic'),
      github,
      // A node's page, as Link props: in the wiki ({ to }), or on GitHub ({ href }). `topic`
      // undefined: either kind. The map's areas (region:<title>) are no folder of the roadmap and
      // have no page (null), only their place on the map.
      node: (id, topic) => {
        if (id.startsWith('region:')) return null;
        return inWiki(id, topic) ? { to: `/wiki/${encode(id)}` } : { href: github(id, topic) };
      },
      map: (id, topic = false) => {
        const place = `${topic ? 'part' : 'result'}=${encodeURIComponent(id)}`;
        return hashRouter ? `/explorer?${place}` : `/explorer#${place}`;
      },
      page: (path, q) => (q ? `${path}?q=${encodeURIComponent(q)}` : path),
      source: (record) => {
        const file = leanFile(record);
        const lib = record.library;
        if (!file || !lib.commit) return null;
        return `${lib.repo}/blob/${lib.commit}/${file.split('/').map(encodeURIComponent).join('/')}${record.line ? `#L${record.line}` : ''}`;
      },
      docs: (record) => {
        if (record.library.id === 'atlas' || !record.file || record.declKind === 'wanted') return null;
        return `${MATHLIB_DOCS}${record.file.replace(/\.lean$/, '')}.html#${encodeURIComponent(record.name)}`;
      },
      findInRepo: (record) => {
        const last = record.name.split('.').pop();
        return `https://github.com/search?q=${encodeURIComponent(`repo:${new URL(record.library.repo).pathname.slice(1)} ${last}`)}&type=code`;
      },
    };
  }, [base, hashRouter, manifest, wikiIndex, repo]);
}

// Link-outs for a query, opened in the reader's browser: Mathlib's documentation search and
// Loogle, which searches Mathlib by name, type pattern or constant.
export function mathlibLinks(query) {
  const q = encodeURIComponent(query.trim());
  return {
    docs: `${MATHLIB_DOCS}search.html?q=${q}`,
    loogle: `https://loogle.lean-lang.org/?q=${q}`,
  };
}
