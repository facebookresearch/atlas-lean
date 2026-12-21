/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { Suspense, lazy, useEffect, useState } from 'react';
import Link from '@docusaurus/Link';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import { number } from './stages';
import styles from './styles.module.css';

// The site's wiki pages, loaded with the first selection the panel shows, so they never delay the map.
const EmbeddedWiki = lazy(() => import('../wiki/WikiNode').then((module) => ({
  default: function Embedded({ id }) {
    return <module.Embedded.Provider value={true}><module.default id={id} /></module.Embedded.Provider>;
  },
})));

const LEAD = 'Find your way into mathematics, from what you already know to what you want to understand. Each page explains a result and links to the results it builds on.';

// The whole graph, or an area: the Learn lead, then its areas or fields, each going to its place on the map.
function Overview({ map, selection }) {
  const [rows, setRows] = useState(null);
  useEffect(() => {
    let live = true;
    map.children(selection.kind === 'root' ? null : selection.id).then((list) => live && setRows(list));
    return () => {
      live = false;
    };
  }, [map, selection.id, selection.kind]);
  const root = selection.kind === 'root';
  const { results, fully_proved: proved } = selection.summary;
  return (
    <article className={styles.overview}>
      {!root && <p className="atlas-eyebrow">Area</p>}
      <h2>{selection.title}</h2>
      <p className={styles.overviewFacts}>
        {root ? `${number(rows ? rows.reduce((sum, row) => sum + (row.parts || 0), 0) : 0)} fields · ` : `${number(rows ? rows.length : 0)} fields · `}
        {number(proved)} of {number(results)} results proved
      </p>
      {root && <p>{LEAD}</p>}
      <h3>{root ? 'Areas' : 'Fields'}</h3>
      <ul className={styles.overviewList}>
        {(rows || []).map((row) => (
          <li key={row.id}>
            <button type="button" onClick={() => map.goTo(row.id)}>{row.title}</button>
            <span>{row.percent}%</span>
          </li>
        ))}
      </ul>
    </article>
  );
}

// The Learn panel's body: the selection's wiki page. A link in it to another wiki page goes to that place on the map,
// where the panel shows it.
export default function Learn({ map, selection }) {
  const { siteConfig } = useDocusaurusContext();
  const hashRouter = siteConfig.future?.experimental_router === 'hash';
  const wikiBase = useBaseUrl('/wiki/');
  if (!selection) return null;
  const follow = (event) => {
    const link = event.target.closest && event.target.closest('a[href]');
    if (!link || event.metaKey || event.ctrlKey || event.shiftKey || event.button !== 0) return;
    const url = new URL(link.href, window.location.href);
    const path = hashRouter ? url.hash.replace(/^#/, '') : url.pathname;
    const base = hashRouter ? '/wiki/' : wikiBase;
    if (url.origin !== window.location.origin || !path.startsWith(base)) return;
    const id = path.slice(base.length).replace(/\/+$/, '').split('/').map(decodeURIComponent).join('/');
    if (!id) return;
    event.preventDefault();
    map.goTo(id);
  };
  const wiki = selection.kind === 'part' || selection.kind === 'result';
  return (
    <div className={styles.learn} onClickCapture={follow}>
      {wiki ? (
        <Suspense fallback={<p className={styles.loading}>Loading…</p>}>
          <EmbeddedWiki id={selection.id} />
        </Suspense>
      ) : (
        <Overview map={map} selection={selection} />
      )}
    </div>
  );
}

// The full page of the selection: its wiki page, or the wiki's home for the whole graph and the areas.
export function FullPageLink({ selection }) {
  const wiki = selection && (selection.kind === 'part' || selection.kind === 'result');
  const to = wiki ? `/wiki/${selection.id.split('/').map(encodeURIComponent).join('/')}` : '/wiki';
  return (
    <Link to={to} className={styles.iconButton} aria-label="Open the full page" title="Open the full page">
      <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M14 5h5v5M19 5l-8 8M10 6H6a1 1 0 0 0-1 1v11a1 1 0 0 0 1 1h11a1 1 0 0 0 1-1v-4" /></svg>
    </Link>
  );
}
