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
// leading slash); `hash` is kept, except where the address names a part of the map; `sections` are the build's
// (docusaurus.config.js). The 404 page applies it; plugins/redirects writes plain redirect pages for the old entry
// points, and the home page sends the map's old #part= and #result= addresses on to the Graph page.
const MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/';

// The old explorer's page for a chapter (dependencies/chapters/<id>.html) or a folder (dependencies/scopes/<id>.html),
// with the part's id; its chapter page for the whole roadmap was dependencies/chapters/roadmap.html.
const OLD_EXPLORER_PART = /^dependencies\/(?:chapters|scopes)\/(.+)\.html$/;

const decoded = (text) => {
  try {
    return decodeURIComponent(text);
  } catch {
    return text;
  }
};

export function oldSiteTarget(path, hash, repo, sections) {
  const page = path.replace(/(^|\/)index\.html$/, '').replace(/\.html$/, '').replace(/\/$/, '');
  const [first, ...rest] = page.split('/');
  const tail = rest.join('/');
  if (first === 'roadmap') return tail ? { page: tail, hash } : { to: '/wiki' };
  if (page === 'dependencies/map' || first === 'coverage') return { to: `/explorer${hash}` };
  // The old explorer: its project page (dependencies.html) and its whole graph (dependencies/full.html) open the Graph
  // page; a chapter's or a folder's page opens it at that part, which the map looks up in its moved lists if the
  // roadmap has moved it since.
  if (page === 'dependencies' || page === 'dependencies/full') return { to: `/explorer${hash}` };
  const part = path.match(OLD_EXPLORER_PART)?.[1];
  if (part) return { to: part === 'roadmap' ? '/explorer' : `/explorer#part=${encodeURIComponent(decoded(part))}` };
  if (first === 'mathlib') return tail ? { href: `${MATHLIB_DOCS}${tail}.html${hash}` } : sections.build ? { to: '/build' } : { href: MATHLIB_DOCS };
  if (first === 'sources') return { href: tail ? `${repo}/blob/main/${/\.\w+$/.test(tail) ? tail : `${tail}.lean`}` : repo };
  return null;
}

// The map's old addresses on the home page (#part=…, #result=…) belong to the Graph page.
export const isOldMapHash = (hash) => /^#(part|result)=/.test(hash);
