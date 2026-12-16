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
// leading slash); `hash` is kept; `sections` are the build's (docusaurus.config.js). The 404 page applies it;
// plugins/redirects writes plain redirect pages for the old entry points, and the home page sends the map's old
// #part= and #result= addresses on to the Graph page.
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/';

// The old explorer's page for a chapter (dependencies/chapters/<id>.html) or a folder (dependencies/scopes/<id>.html),
// with its id; the chapter page of the whole roadmap was dependencies/chapters/roadmap.html.
const OLD_EXPLORER_PAGE = /^dependencies\/(?:chapters|scopes)\/(.+)\.html$/;

export function oldSiteTarget(path, hash, repo, sections) {
  const page = path.replace(/(^|\/)index\.html$/, '').replace(/\.html$/, '').replace(/\/$/, '');
  const [first, ...rest] = page.split('/');
  const tail = rest.join('/');
  if (first === 'roadmap') return tail ? { page: tail, hash } : { to: '/wiki' };
  if (page === 'dependencies/map' || first === 'coverage') return { to: `/explorer${hash}` };
  // The old explorer. Its project page (dependencies.html) and its whole graph (dependencies/full.html) open the Graph
  // page. The old site already sent a chapter's or a folder's page on to that chapter's or folder's page in its book
  // (roadmap/<id>/index.html), so each opens the wiki page of its id, as that address does: looked up in the moved
  // lists first, and for an id the graph no longer has, the wiki's page not found, with the nearest topic.
  if (page === 'dependencies' || page === 'dependencies/full') return { to: `/explorer${hash}` };
  const id = path.match(OLD_EXPLORER_PAGE)?.[1];
  if (id) return id === 'roadmap' ? { to: '/wiki' } : { page: id, hash };
  if (first === 'mathlib') return tail ? { href: `${MATHLIB_DOCS}${tail}.html${hash}` } : sections.build ? { to: '/build' } : { href: MATHLIB_DOCS };
  if (first === 'sources') return { href: tail ? `${repo}/blob/main/${/\.\w+$/.test(tail) ? tail : `${tail}.lean`}` : repo };
  return null;
}

// The map's old addresses on the home page (#part=…, #result=…) belong to the Graph page.
export const isOldMapHash = (hash) => /^#(part|result)=/.test(hash);
