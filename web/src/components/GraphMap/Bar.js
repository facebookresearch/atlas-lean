/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useEffect, useRef, useState } from 'react';
import clsx from 'clsx';
import Link from '@docusaurus/Link';
import { highlight } from '../../search/fuzzy.mjs';
import styles from './styles.module.css';

const GROUPS = [['area', 'Areas'], ['part', 'Parts'], ['result', 'Results']];
const FIT = 'Fit the selection on screen (the whole graph if nothing is selected)';

const Icon = ({ d }) => (
  <svg viewBox="0 0 24 24" aria-hidden="true">
    <path d={d} />
  </svg>
);

// The control bar, on one line over the map: search, then zoom out and in, recenter, up one level, and the site's
// footer. Search shows
// the top hits grouped by kind as the reader types, dims what does not match on the map, and Enter goes to the first
// hit (or the one chosen with the arrow keys).
export default function Bar({ map, canUp, searchRef, about, onAbout }) {
  const [query, setQuery] = useState('');
  const [found, setFound] = useState(null);
  const [active, setActive] = useState(0);
  const [open, setOpen] = useState(false);
  const [loading, setLoading] = useState(false);
  const box = useRef(null);

  useEffect(() => {
    if (!map) return undefined;
    const text = query.trim();
    if (!text) {
      map.clearSearch();
      setFound(null);
      return undefined;
    }
    let live = true;
    setLoading(true);
    const timer = setTimeout(() => {
      map.search(text).then((result) => {
        if (!live) return;
        setLoading(false);
        setFound(result);
        setActive(0);
      }, () => live && setLoading(false));
    }, 120);
    return () => {
      live = false;
      clearTimeout(timer);
    };
  }, [map, query]);

  useEffect(() => {
    const away = (event) => {
      if (box.current && !box.current.contains(event.target)) setOpen(false);
    };
    document.addEventListener('pointerdown', away);
    return () => document.removeEventListener('pointerdown', away);
  }, []);

  const hits = found?.hits || [];
  const go = (hit) => {
    if (!hit || !map) return;
    setOpen(false);
    map.goTo(hit.id);
    map.focus();
  };
  const onKeyDown = (event) => {
    if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
      if (!hits.length) return;
      event.preventDefault();
      setOpen(true);
      setActive((at) => (at + (event.key === 'ArrowDown' ? 1 : hits.length - 1)) % hits.length);
    } else if (event.key === 'Enter') {
      event.preventDefault();
      go(hits[active] || hits[0]);
    } else if (event.key === 'Escape') {
      // As in the prototype: Escape clears the search and leaves the box.
      event.stopPropagation();
      setQuery('');
      setOpen(false);
      event.currentTarget.blur();
    }
  };

  const listId = 'graph-search-hits';
  const showList = open && query.trim() && (found || loading);
  return (
    <div className={styles.barWrap}>
      <div className={styles.bar} role="toolbar" aria-label="Graph controls" ref={box}>
        <label className={styles.search}>
          <Icon d="M16 16l4 4M17.5 11a6.5 6.5 0 1 1-13 0 6.5 6.5 0 0 1 13 0z" />
          <input
            ref={searchRef}
            type="search"
            value={query}
            placeholder="Search the graph"
            aria-label="Search the graph: areas, parts and results"
            aria-keyshortcuts="/"
            autoComplete="off"
            spellCheck="false"
            role="combobox"
            aria-expanded={Boolean(showList)}
            aria-controls={listId}
            aria-activedescendant={showList && hits[active] ? `${listId}-${active}` : undefined}
            onChange={(event) => {
              setQuery(event.target.value);
              setOpen(true);
            }}
            onFocus={() => setOpen(true)}
            onBlur={() => setTimeout(() => setOpen(false), 150)}
            onKeyDown={onKeyDown}
          />
          {found && query.trim() && <span className={styles.matchCount} aria-live="polite">{found.total.toLocaleString('en-GB')}</span>}
        </label>
        <span className={styles.sep} aria-hidden="true" />
        <button type="button" className={clsx(styles.iconButton, styles.tip)} onClick={() => map?.zoomOut()} aria-label="Zoom out" aria-keyshortcuts="-" data-tip="Zoom out" data-key="−">
          <Icon d="M6 12h12" />
        </button>
        <button type="button" className={clsx(styles.iconButton, styles.tip)} onClick={() => map?.zoomIn()} aria-label="Zoom in" aria-keyshortcuts="+" data-tip="Zoom in" data-key="+">
          <Icon d="M6 12h12M12 6v12" />
        </button>
        <button type="button" className={clsx(styles.iconButton, styles.tip)} onClick={() => map?.recenter()} aria-label={FIT} aria-keyshortcuts="0" data-tip={FIT} data-key="0">
          <Icon d="M9 5H5v4M15 5h4v4M9 19H5v-4M15 19h4v-4" />
        </button>
        <button type="button" className={clsx(styles.iconButton, styles.tip)} onClick={() => canUp && map?.up()} aria-disabled={!canUp} aria-label={canUp ? 'Go up one level' : 'Already at the top'} aria-keyshortcuts="Backspace" data-tip={canUp ? 'Go up one level' : 'Already at the top'} data-key={canUp ? 'Backspace' : undefined}>
          <Icon d="M12 19V5M6 11l6-6 6 6" />
        </button>
        {onAbout && (
          <>
            <span className={styles.sep} aria-hidden="true" />
            <button type="button" className={clsx(styles.iconButton, styles.tip, styles.tipEnd)} onClick={onAbout} aria-label="About this site: links, contact and legal" aria-expanded={about} data-tip="About this site: links, contact and legal">
              <Icon d="M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18zM12 11v5.5M12 7.6v.1" />
            </button>
          </>
        )}
        {showList && (
          <div className={styles.hits} id={listId} role="listbox" aria-label="Search results">
            {!found ? (
              <p className={styles.hitNote}>Loading every result’s name…</p>
            ) : !hits.length ? (
              <p className={styles.hitNote}>No match</p>
            ) : (
              GROUPS.map(([kind, title]) => {
                const group = hits.map((hit, index) => [hit, index]).filter(([hit]) => (kind === 'result' ? hit.kind === 'result' : hit.kind === kind));
                if (!group.length) return null;
                return (
                  <div key={kind} role="group" aria-label={title}>
                    <p className={styles.hitGroup}>{title}</p>
                    {group.map(([hit, index]) => (
                      <button
                        type="button"
                        key={hit.id}
                        id={`${listId}-${index}`}
                        role="option"
                        aria-selected={index === active}
                        className={styles.hit}
                        onMouseEnter={() => setActive(index)}
                        onMouseDown={(event) => event.preventDefault()}
                        onClick={() => go(hit)}>
                        <span className={clsx(styles.dot, hit.stage && styles[`stage-${hit.stage}`])} aria-hidden="true" />
                        <span className={styles.hitTitle}>
                          {highlight(hit.title, new Set(hit.marks || [])).map(([piece, on], k) => (on ? <mark key={k}>{piece}</mark> : piece))}
                        </span>
                        {hit.close && <em className={styles.hitClose}>close match</em>}
                        <small className={styles.hitPath}>{hit.path || 'Area'}</small>
                      </button>
                    ))}
                  </div>
                );
              })
            )}
            {found && (
              <p className={styles.hitFoot}>
                <span>{found.total.toLocaleString('en-GB')} {found.total === 1 ? 'match' : 'matches'} on the map</span>
                <Link to={`/search?q=${encodeURIComponent(query.trim())}`}>See all in Search →</Link>
              </p>
            )}
          </div>
        )}
      </div>
    </div>
  );
}
