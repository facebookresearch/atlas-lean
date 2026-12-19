/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import { useMemo } from 'react';
import { usePluginData } from '@docusaurus/useGlobalData';
import useBaseUrl from '@docusaurus/useBaseUrl';

// Node ids are paths under the roadmap folder (`source.path`) without `.md`; a folder's id is its path, and the
// roadmap itself is ''. A node's address is /wiki/<id>.
export const parentOf = (id) => (id.includes('/') ? id.slice(0, id.lastIndexOf('/')) : '');
export const nameOf = (id) => id.slice(id.lastIndexOf('/') + 1);
export const join = (folder, name) => (folder ? `${folder}/${name}` : name);
export const wikiPath = (id) => (id ? `/wiki/${id}` : '/wiki');

// Autoform states, named as on the home page where it names them.
const STAGES = {
  fully_proved: ['Proved', 'done'],
  proved: ['Proved', 'done'],
  mathlib: ['In Mathlib', 'done'],
  defined: ['Defined', 'done'],
  can_prove: ['Ready to prove', 'ready'],
  conditional: ['Proved under assumptions', 'ready'],
  stated: ['Stated', 'ready'],
  can_state: ['Ready to state', 'ready'],
  not_ready: ['Waiting', 'waiting'],
  planned: ['Planned', 'planned'],
};

export function stageOf(code) {
  if (!code) return null;
  const [label, tone] = STAGES[code] || [code.replace(/_/g, ' '), 'planned'];
  return { code, label, tone };
}

// Same rule as Scope in scripts/refresh-wiki.py: every folder (or those down to outline_depth),
// and every folder and page under a `full` prefix.
function makeScope({ outline_depth: depth = null, full = [] } = {}) {
  const covered = (folder) => full.some((p) => folder === p || folder.startsWith(`${p}/`));
  return {
    folder: (id) => depth === null || (id ? id.split('/').length : 0) <= depth || covered(id) || full.some((p) => p.startsWith(`${id}/`)),
    page: (id) => covered(parentOf(id)),
  };
}

const cache = new Map();

// Resolves to the parsed JSON, or null when the file is not there. A static host answers a missing
// path with the site's 404 page, so a body that is not JSON counts as missing.
export function loadJson(url) {
  if (!cache.has(url)) {
    const request = fetch(url).then(async (res) => {
      if (!res.ok) return null;
      const text = await res.text();
      try {
        return JSON.parse(text);
      } catch {
        return null;
      }
    });
    request.catch(() => cache.delete(url));
    cache.set(url, request);
  }
  return cache.get(url);
}

function normalize(path) {
  const out = [];
  for (const part of path.split('/')) {
    if (part === '..') {
      if (!out.length) return null;
      out.pop();
    } else if (part && part !== '.') {
      out.push(part);
    }
  }
  return out.join('/');
}

export function useWiki() {
  const data = usePluginData('atlas-wiki') || {};
  const root = useBaseUrl('/wiki/');
  return useMemo(() => {
    const repo = data.source?.repo || 'https://github.com/facebookresearch/atlas-lean';
    const commit = data.source?.commit || 'main';
    const roadmap = data.source?.path || 'graph/roadmap';
    const scope = makeScope(data.scope);
    const fields = new Map();
    for (const area of data.areas || []) {
      for (const field of area.fields) fields.set(field.id, { ...field, area: area.title });
    }
    const encode = (id) => id.split('/').map(encodeURIComponent).join('/');
    const github = (repoPath, folder = false) => `${repo}/${folder ? 'tree' : 'blob'}/${commit}/${repoPath}`;

    // Where a link in the markdown of `source` (a path under the roadmap) goes: { id } for a
    // wiki node in the snapshot, { url } for anything else (on GitHub at the pinned commit).
    const resolve = (href, source) => {
      if (!href) return null;
      if (/^[a-z][a-z0-9+.-]*:/i.test(href)) return { url: href };
      if (href.startsWith('#')) return { url: `${github(`${roadmap}/${source}`)}${href}` };
      const path = normalize(`${roadmap}/${parentOf(source)}/${href.split(/[?#]/)[0]}`);
      if (path === null) return null;
      const inRoadmap = path === roadmap || path.startsWith(`${roadmap}/`);
      const rel = inRoadmap ? path.slice(roadmap.length + 1) : null;
      if (rel !== null && (rel === '' || rel === 'README.md' || rel.endsWith('/README.md') || !/\.[a-z0-9]+$/i.test(rel))) {
        const id = rel.replace(/\/?README\.md$/, '');
        return scope.folder(id) ? { id, folder: true } : { url: github(path, true), outside: true };
      }
      if (rel !== null && rel.endsWith('.md')) {
        const id = rel.slice(0, -3);
        return scope.page(id) ? { id } : { url: github(path), outside: true };
      }
      return { url: github(path, !/\.[a-z0-9]+$/i.test(path)), outside: true };
    };

    const shard = (kind, id) => `${root}${kind}/${encode(id || '_root')}.json`;

    return {
      ready: Boolean(data.source),
      source: data.source,
      areas: data.areas || [],
      scope,
      fields,
      commit,
      load: (kind, id) => loadJson(shard(kind, id)),
      github,
      sourceUrl: (id, folder) => github(folder ? `${roadmap}/${id}${id ? '/' : ''}README.md` : `${roadmap}/${id}.md`),
      folderUrl: (id) => github(id ? `${roadmap}/${id}` : roadmap, true),
      resolve,
    };
  }, [data, root]);
}

// What a node id is in the snapshot: a folder, a page, outside the snapshot, or not in the graph.
export async function resolveNode(id, wiki) {
  const parent = parentOf(id);
  const name = nameOf(id);
  if (!parent) {
    if (!wiki.fields.has(id)) return { status: 'missing' };
    const folder = await wiki.load('f', id);
    return folder ? { status: 'folder', folder } : { status: 'error' };
  }
  if (!wiki.scope.folder(parent)) return { status: 'outside' };
  const up = await wiki.load('f', parent);
  if (!up) return { status: 'missing' };
  if (up.folders.some((e) => e[0] === name)) {
    if (!wiki.scope.folder(id)) return { status: 'outside', parent: up, folder: true };
    const folder = await wiki.load('f', id);
    return folder ? { status: 'folder', folder } : { status: 'error' };
  }
  const entry = up.pages.find((e) => e[0] === name);
  if (!entry) return { status: 'missing', parent: up };
  if (!wiki.scope.page(id)) return { status: 'outside', parent: up, entry };
  const shard = await wiki.load('p', parent);
  const page = shard?.pages?.[name];
  return page ? { status: 'page', page, shard, parent: up } : { status: 'error' };
}
