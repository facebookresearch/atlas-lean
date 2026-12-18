/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useCallback, useEffect, useRef, useState } from 'react';
import { useHistory, useLocation } from '@docusaurus/router';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import { useThemeConfig } from '@docusaurus/theme-common';
import Footer from '@theme/Footer';
import clsx from 'clsx';
import snapshot from '@atlas/map-pin';
import Bar from './Bar';
import Panel from './Panel';
import Navigation, { SourceLine } from './Navigation';
import Learn, { FullPageLink } from './Learn';
import HoverCard from './HoverCard';
import styles from './styles.module.css';

export const TITLE = 'The Graph of all Maths';
const encode = (id) => id.split('/').map(encodeURIComponent).join('/');
const DEFAULTS = { edges: false, bands: false, syllabus: false, sources: false };
// Each Display option's name in the address.
const PARAMS = { edges: 'edges', bands: 'progress', syllabus: 'syllabus', sources: 'sources' };

// The Display options in the address, after the place: edges=on, progress=on (the defaults, off, are left out).
function readDisplay(hash) {
  const query = hash.includes('?') ? hash.slice(hash.indexOf('?') + 1) : hash.replace(/^#/, '');
  const params = new URLSearchParams(query);
  const on = (key) => (params.get(PARAMS[key]) ? params.get(PARAMS[key]) !== 'off' : DEFAULTS[key]);
  return { edges: on('edges'), bands: on('bands'), syllabus: on('syllabus'), sources: on('sources') };
}
const displayParams = (display) =>
  Object.entries(display).filter(([key, on]) => on !== DEFAULTS[key]).map(([key, on]) => `${PARAMS[key]}=${on ? 'on' : 'off'}`).join('&');

// The address with these Display options, its place kept.
function withDisplay(display, hashRouter) {
  const { pathname, search, hash } = window.location;
  const route = hashRouter ? hash.replace(/\?.*$/, '') : '';
  const query = hashRouter ? (hash.includes('?') ? hash.slice(hash.indexOf('?') + 1) : '') : hash.replace(/^#/, '');
  const params = new URLSearchParams(query);
  Object.values(PARAMS).forEach((name) => params.delete(name));
  const rest = [params.toString(), displayParams(display)].filter(Boolean).join('&');
  return hashRouter ? `${pathname}${search}${route}${rest ? `?${rest}` : ''}` : `${pathname}${search}${rest ? `#${rest}` : ''}`;
}

// The Graph page: the map, full-bleed under the navbar, with the control bar over it, the Navigation panel on the left
// and the Learn panel on the right, both folded at first, and a card for what the pointer is over. The map's code
// loads with the page, in the browser only (mount.js).
export default function GraphMap() {
  const box = useRef(null);
  const frame = useRef(null);
  const card = useRef(null);
  const searchRef = useRef(null);
  const history = useHistory();
  const { pathname } = useLocation();
  const { siteConfig } = useDocusaurusContext();
  const hashRouter = siteConfig.future?.experimental_router === 'hash';
  const data = useBaseUrl(`/${snapshot.data}`);
  const baseUrl = useBaseUrl('/');
  const wiki = useBaseUrl('/wiki/');
  const repo = siteConfig.customFields.repo;

  const [map, setMap] = useState(null);
  const [view, setView] = useState(null);
  const [whole, setWhole] = useState(null);
  const [left, setLeft] = useState(false);
  const [right, setRight] = useState(false);
  const [about, setAbout] = useState(false);
  // A build without a footer has no sheet to open it in.
  const footer = Boolean(useThemeConfig().footer);
  const [tall, setTall] = useState(false);
  // What the panels cover, for the map's fits (read when it fits), and the history entry an open phone sheet adds.
  const openRef = useRef({ left: false, right: false });
  const sheetEntry = useRef(false);
  const [display, setDisplay] = useState(DEFAULTS);
  const displayRef = useRef(DEFAULTS);

  useEffect(() => {
    const container = box.current;
    const start = readDisplay(window.location.hash);
    displayRef.current = start;
    setDisplay(start);
    const wikiHref = (id) =>
      hashRouter
        ? new URL(`#/wiki/${encode(id)}`, window.location.href).href
        : new URL(`${wiki}${encode(id)}${siteConfig.trailingSlash ? '/' : ''}`, window.location.href).href;
    const githubHref = (id) => `${repo}/blob/${snapshot.commit}/${snapshot.pages_root}/${encode(id)}.md`;

    // The map fills the window below the navbar.
    const fit = () => {
      const top = frame.current.getBoundingClientRect().top + window.scrollY;
      frame.current.style.setProperty('--graph-top', `${Math.round(top)}px`);
    };
    fit();
    window.addEventListener('resize', fit);

    // Links in the map: a page of this site opens in the site's router, any other in a new tab.
    const follow = (event) => {
      if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
      const link = event.target.closest && event.target.closest('a[href]');
      if (!link || !container.contains(link)) return;
      const url = new URL(link.href, window.location.href);
      const here = new URL(window.location.href);
      let to = null;
      if (hashRouter && url.origin === here.origin && url.pathname === here.pathname && url.hash.startsWith('#/')) to = url.hash.slice(1);
      else if (!hashRouter && url.origin === here.origin && url.pathname.startsWith(baseUrl)) to = url.pathname + url.search + url.hash;
      event.preventDefault();
      if (to !== null) history.push(to);
      else window.open(url.href, '_blank', 'noopener,noreferrer');
    };
    container.addEventListener('click', follow, true);

    let controls = null;
    let gone = false;
    let unsubscribe = null;
    import('./mount').then(({ default: mountGraphMap }) => {
      if (gone) return;
      controls = mountGraphMap(container, {
        base: new URL(data, document.baseURI).href,
        split: snapshot.split || {},
        wikiHref,
        githubHref,
        hashRoute: hashRouter ? pathname : null,
        extra: () => displayParams(displayRef.current),
        rootTitle: TITLE,
        // Every fit frames the visible map: the stage less the bar and any open panel (on a phone, less the open sheet,
        // its tabs and the bar), as in the prototype.
        inset: () => {
          const root = frame.current;
          const bar = root && root.querySelector('[role=toolbar]');
          const barRoom = bar ? bar.offsetHeight + 28 : 0;
          const { left: l, right: r } = openRef.current;
          const width = (label) => root?.querySelector(`aside[aria-label=${label}]`)?.offsetWidth || 0;
          if (window.matchMedia('(max-width: 600px)').matches) {
            const sheet = l || r ? root.querySelector(`aside[aria-label=${l ? 'Navigation' : 'Learn'}]`) : null;
            return { bottom: (sheet ? sheet.offsetHeight : 0) + 54 + barRoom };
          }
          return { top: barRoom, left: l ? width('Navigation') : 0, right: r ? width('Learn') : 0 };
        },
        // On a phone, Back closes an open sheet: the entry it added is the page's, not the map's (as is the step back a
        // sheet closed another way takes to remove its entry).
        ownsPop: () => {
          if (!sheetEntry.current) return false;
          sheetEntry.current = false;
          setLeft(false);
          setRight(false);
          setAbout(false);
          return true;
        },
        onPush: () => { sheetEntry.current = false; },
        display: start,
        onHover: (info) => (info ? card.current?.show(info) : card.current?.hide()),
        onHoverMove: (x, y) => card.current?.move(x, y),
      });
      unsubscribe = controls.subscribe((next) => {
        setView(next);
        setWhole((prev) => prev || controls.describe(null));
      });
      setMap(controls);
    });
    return () => {
      gone = true;
      window.removeEventListener('resize', fit);
      container.removeEventListener('click', follow, true);
      if (unsubscribe) unsubscribe();
      if (controls) controls.destroy();
    };
    // Mounted once: a new address under this page is the map's own (its #result= or #part=).
  }, []);

  // The panels open and close from their tabs only, never with the selection, and opening one does not move the map.
  // On a phone one sheet shows at a time, the card goes, and the open sheet takes a history entry so Back closes it.
  const phone = () => window.matchMedia('(max-width: 600px)').matches;
  useEffect(() => {
    openRef.current = { left, right };
    if (!left && !right) setTall(false);
  }, [left, right]);
  const opened = () => {
    if (!phone()) return;
    card.current?.hide();
    if (!sheetEntry.current) {
      try {
        window.history.pushState({ ...window.history.state, sheet: 1 }, '', window.location.href);
        sheetEntry.current = true;
      } catch (_e) { /* a sandboxed frame */ }
    }
  };
  // A sheet closed by its tab or Escape takes its history entry away, so Back never has a dead step.
  const closed = () => {
    if (phone() && sheetEntry.current) window.history.back();
  };
  const toggle = (side) => {
    const open = openRef.current[side];
    if (!open && phone()) {
      (side === 'left' ? setRight : setLeft)(false);
      setAbout(false);
      opened();
    }
    if (open) closed();
    openRef.current = { ...openRef.current, [side]: !open };
    (side === 'left' ? setLeft : setRight)(!open);
  };
  const toggleRight = useCallback(() => toggle('right'), []); // eslint-disable-line react-hooks/exhaustive-deps
  const toggleLeft = useCallback(() => toggle('left'), []); // eslint-disable-line react-hooks/exhaustive-deps
  // The site's footer, as a sheet over the bottom of the map.
  const toggleAbout = useCallback(() => setAbout((open) => {
    if (!open && phone()) { setLeft(false); setRight(false); }
    return !open;
  }), []);

  const changeDisplay = useCallback((next) => {
    const merged = { ...displayRef.current, ...next };
    displayRef.current = merged;
    setDisplay(merged);
    map?.setDisplay(merged);
    window.history.replaceState(window.history.state, '', withDisplay(merged, hashRouter));
  }, [map, hashRouter]);

  // On a touch screen a long press on a control shows its tooltip (and does not press it), as in the prototype.
  useEffect(() => {
    const root = frame.current;
    let timer = 0, shown = null;
    const down = (event) => {
      const el = event.pointerType !== 'mouse' && event.target.closest && event.target.closest(`.${styles.tip}`);
      if (!el) return;
      timer = setTimeout(() => { shown = el; el.classList.add(styles.tipShow); }, 500);
    };
    const up = () => {
      clearTimeout(timer);
      const el = shown;
      if (el) setTimeout(() => el.classList.remove(styles.tipShow), 1500);
    };
    const click = (event) => {
      if (shown && shown.contains(event.target)) {
        event.preventDefault();
        event.stopPropagation();
        shown = null;
      }
    };
    root.addEventListener('pointerdown', down);
    root.addEventListener('pointerup', up);
    root.addEventListener('pointercancel', up);
    root.addEventListener('click', click, true);
    return () => {
      root.removeEventListener('pointerdown', down);
      root.removeEventListener('pointerup', up);
      root.removeEventListener('pointercancel', up);
      root.removeEventListener('click', click, true);
    };
  }, []);

  // The page's keys, while no field has the focus: / search, + and − zoom, 0 recenter, Backspace up, [ and ] the
  // panels, Escape the card, then the Learn panel, then the Navigation panel, then a local graph.
  useEffect(() => {
    if (!map) return undefined;
    const onKey = (event) => {
      if (event.altKey || event.metaKey || event.ctrlKey || event.defaultPrevented) return;
      const active = document.activeElement;
      if (active && (/^(INPUT|TEXTAREA|SELECT)$/.test(active.tagName) || active.isContentEditable)) return;
      const key = event.key;
      if (key === '/') searchRef.current?.focus();
      else if (key === '+' || key === '=') map.zoomIn();
      else if (key === '-' || key === '−' || key === '_') map.zoomOut();
      else if (key === '0') map.recenter();
      else if (key === 'Backspace') map.up();
      else if (key === '[') toggleLeft();
      else if (key === ']') toggleRight();
      else if (key === 'Escape') {
        if (about) setAbout(false);
        else if (card.current?.shown()) card.current.hide();
        else if (right) toggleRight();
        else if (left) toggleLeft();
        else if (!map.closeLocal()) return;
      } else return;
      event.preventDefault();
    };
    document.addEventListener('keydown', onKey);
    return () => document.removeEventListener('keydown', onKey);
  }, [map, left, right, about, toggleLeft, toggleRight]);

  const selection = view?.selection;
  return (
    <div ref={frame} className={clsx(styles.frame, left && styles.leftOpen, right && styles.rightOpen, tall && styles.sheetTall)}>
      <div ref={box} className={styles.map} />
      <Bar map={map} canUp={Boolean(view?.canUp)} searchRef={searchRef} about={about} onAbout={footer ? toggleAbout : null} />
      <Panel
        side="left"
        label="Navigation"
        shortcut="["
        open={left}
        onToggle={toggleLeft}
        onTall={setTall}>
        {map && <Navigation map={map} view={view} whole={whole} display={display} onDisplay={changeDisplay} />}
      </Panel>
      <Panel
        side="right"
        label="Learn"
        shortcut="]"
        open={right}
        onToggle={toggleRight}
        onTall={setTall}
        head={<FullPageLink selection={selection} />}
        foot={<SourceLine selection={selection} repo={repo} snapshot={snapshot} />}>
        {map && right && <Learn map={map} selection={selection} />}
      </Panel>
      <div className={styles.sheetTabs} role="group" aria-label="Panels">
        <button type="button" aria-pressed={left} onClick={toggleLeft}>Navigation</button>
        <button type="button" aria-pressed={right} onClick={toggleRight}>Learn</button>
      </div>
      <HoverCard ref={card} stage={frame} />
      {about && (
        <>
          <button type="button" className={styles.aboutAway} aria-label="Close" tabIndex={-1} onClick={() => setAbout(false)} />
          <div className={styles.about} role="dialog" aria-label="About this site">
            <button type="button" className={clsx(styles.iconButton, styles.aboutClose)} onClick={() => setAbout(false)} aria-label="Close" title="Close  Escape">
              <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 6l12 12M18 6L6 18" /></svg>
            </button>
            <Footer />
          </div>
        </>
      )}
    </div>
  );
}
