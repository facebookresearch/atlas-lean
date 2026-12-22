/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Where an address of the old public site (atlas-lean's earlier GitHub Pages site, which this one replaces) leads
// now: { to } for a page of this site, { href } for one elsewhere, { page } for a roadmap page or folder (a wiki id,
// which the 404 page first looks up in the map's moved lists), or null. `path` is relative to the site's base URL (no
// leading slash); `hash` is kept, except an old explorer address's #node=, which names the page; `sections` are the
// build's (docusaurus.config.js). The 404 page applies it; plugins/redirects writes plain redirect pages for the old
// entry points, and the home page sends the map's old #part= and #result= addresses on to the Graph page.
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/';
// The old site's sources/ followed the repository's layout of the time, with the Lean libraries at its root. Each now
// lives under library/, and each test library under library/tests/.
const LIBRARIES = ['CSLibExt', 'Domains', 'MathlibExt', 'PhyslibExt', 'WantedExt'];
const TEST_LIBRARIES = ['CSLibExtTest', 'DomainsTest', 'MathlibExtTest', 'PhyslibExtTest'];

function repositoryPath(file) {
  const root = file.split('/')[0];
  if (LIBRARIES.includes(root)) return `library/${file}`;
  if (TEST_LIBRARIES.includes(root)) return `library/tests/${file}`;
  return file;
}

// The old explorer's page for a chapter (dependencies/chapters/<id>.html) or a folder (dependencies/scopes/<id>.html),
// as `page` has it, with its id; the chapter page of the whole roadmap was dependencies/chapters/roadmap.html. An id
// has no dot, so the explorer's payloads (dependencies/scopes/<id>.json) are not pages.
const OLD_EXPLORER_PAGE = /^dependencies\/(?:chapters|scopes)\/([^.]+)$/;
// The old explorer's address of one result on any of its pages: #node=<id>.
const OLD_EXPLORER_NODE = /^#node=([^&]+)/;

// The id an old explorer address names in its #node= hash, or null.
function explorerNode(hash) {
  const id = hash.match(OLD_EXPLORER_NODE)?.[1];
  if (!id) return null;
  try {
    return decodeURIComponent(id);
  } catch {
    return id;
  }
}

export function oldSiteTarget(path, hash, repo, sections) {
  const page = path.replace(/(^|\/)index\.html$/, '').replace(/\.html$/, '').replace(/\/$/, '');
  const [first, ...rest] = page.split('/');
  const tail = rest.join('/');
  if (first === 'roadmap') return tail ? { page: tail, hash } : { to: '/wiki' };
  if (page === 'dependencies/map' || first === 'coverage') return { to: `/explorer${hash}` };
  // The old explorer. Its project page (dependencies.html) and its whole graph (dependencies/full.html) open the Graph
  // page. The old site already sent a chapter's or a folder's page on to that chapter's or folder's page in its book
  // (roadmap/<id>/index.html), so each opens the wiki page of its id, as that address does: looked up in the moved
  // lists first, and for an id the graph no longer has, the wiki's page not found, with the nearest topic. A result
  // the address names (#node=<id>, which the old explorer selected) opens that result's wiki page the same way.
  const explorer = page === 'dependencies' || page === 'dependencies/full';
  const id = explorer ? null : page.match(OLD_EXPLORER_PAGE)?.[1];
  const node = explorer || id ? explorerNode(hash) : null;
  if (node) return { page: node, hash: '' };
  if (explorer) return { to: `/explorer${hash}` };
  if (id) return id === 'roadmap' ? { to: '/wiki' } : { page: id, hash };
  if (first === 'mathlib') return tail ? { href: `${MATHLIB_DOCS}${tail}.html${hash}` } : sections.build ? { to: '/build' } : { href: MATHLIB_DOCS };
  if (first === 'sources') return { href: tail ? `${repo}/blob/main/${repositoryPath(/\.\w+$/.test(tail) ? tail : `${tail}.lean`)}` : repo };
  return null;
}

// The map's old addresses on the home page (#part=…, #result=…) belong to the Graph page.
export const isOldMapHash = (hash) => /^#(part|result)=/.test(hash);
