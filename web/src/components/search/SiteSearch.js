/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import Link from '@docusaurus/Link';
import { useHistory, useLocation } from '@docusaurus/router';
import { usePluginData } from '@docusaurus/useGlobalData';
import clsx from 'clsx';
import { engineFor, loadJson, searchList } from '../../search/engine.mjs';
import { analyse } from '../../search/text.mjs';
import { loadMeaning, meaningScores } from '../../search/meaning.mjs';
import useBaseUrl from '@docusaurus/useBaseUrl';
import { researchProblems, researchProblemUrl } from '../../examples/researchProblems';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import { Item } from './Results';
import { mathlibLinks, useSearchSite } from './site';
import styles from './Search.module.css';

// One search component for the whole site. Each section presets it to what its readers want:
//   all    the /search page: every kind of result, grouped by intent, each group leading on to
//          its section; tabs narrow it to one intent, each tab running that section's preset
//   learn  the wiki: explanations first (topics and pages of the graph)
//   goals  Research: the big goals only, filtered by area
//   lean   Use ATLAS: Lean declarations of Atlas-Lean and Mathlib, by name, pattern or words
// `examples`, where a preset has them, are queries offered before anything is typed.
const PRESETS = {
  all: {
    label: 'Search ATLAS',
    placeholder: 'A topic, a problem, a Lean name…',
    examples: ['Bell numbers', 'Erdős problem', 'Nat.Prime', 'Cauchy–Schwarz'],
  },
  learn: {
    label: 'Search the wiki',
    placeholder: 'A topic or a result…',
  },
  goals: {
    label: 'Search the open problems',
    placeholder: 'A problem or a collection…',
  },
  lean: {
    label: 'Is it already in Lean?',
    placeholder: 'A Lean name, a pattern or words…',
    examples: ['Nat.Prime.two_le', 'Finset.sum_range_succ', 'Real.sqrt x ≤ Real.sqrt y', 'Bell numbers'],
  },
};

// The tabs of the /search page (Goals and Papers belong to the Research section, which a build may leave out), and
// the Lean libraries the Lean results can be narrowed to.
const TABS = [['all', 'All'], ['learn', 'Learn'], ['goals', 'Goals'], ['lean', 'Lean'], ['papers', 'Papers'], ['map', 'Map']];
const RESEARCH_TABS = ['goals', 'papers'];
const tabsFor = (sections) => TABS.filter(([key]) => sections.research || !RESEARCH_TABS.includes(key));
const LIBRARIES = [['atlas', 'Atlas-Lean'], ['mathlib', 'Mathlib'], ['core', 'Lean core'], ['batteries', 'Batteries']];
const PAGE = 30;
const plural = (n, one, many = `${one}s`) => `${n.toLocaleString('en-GB')} ${n === 1 ? one : many}`;

// The search's state in the address: ?q=<query>&in=<tab>&src=<libraries>, defaults left out.
function readParams(location, tabs = TABS) {
  const params = new URLSearchParams(location.search);
  const tab = params.get('in');
  const src = params.get('src')?.split(',').filter((k) => LIBRARIES.some(([id]) => id === k));
  return {
    query: params.get('q') || '',
    tab: tabs.some(([key]) => key === tab) ? tab : 'all',
    sources: new Set(src?.length ? src : LIBRARIES.map(([key]) => key)),
  };
}

function useDebounced(value, ms) {
  const [debounced, setDebounced] = useState(value);
  useEffect(() => {
    const t = setTimeout(() => setDebounced(value), ms);
    return () => clearTimeout(t);
  }, [value, ms]);
  return debounced;
}

// Arrow keys move between the results' main links; Escape goes back to the search box.
function useResultKeys(inputRef, resultsRef) {
  return useCallback((event) => {
    const links = [...(resultsRef.current?.querySelectorAll('[data-result-link]') || [])];
    const at = links.indexOf(document.activeElement);
    if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
      if (!links.length) return;
      event.preventDefault();
      const next = event.key === 'ArrowDown' ? at + 1 : at - 1;
      if (next < 0) inputRef.current?.focus();
      else links[Math.min(next, links.length - 1)].focus();
    } else if (event.key === 'Escape' && at >= 0) {
      event.preventDefault();
      inputRef.current?.focus();
    }
  }, [inputRef, resultsRef]);
}

function Group({ id, title, lead, total, more, children }) {
  return (
    <section className={styles.group} aria-labelledby={id}>
      <header className={styles.groupHead}>
        <h2 id={id} className={styles.groupTitle}>{title}</h2>
        {lead && <p className={styles.groupLead}>{lead}</p>}
      </header>
      <ol className={styles.list}>{children}</ol>
      {more && <p className={styles.more}><Link to={more.to}>{more.label}{total ? ` (${total})` : ''} →</Link></p>}
    </section>
  );
}

// Toggle buttons: `isOn(key)` says which are on, `onPick(key)` is called on a click.
function Chips({ label, options, isOn, onPick }) {
  return (
    <div className={styles.chips} role="group" aria-label={label}>
      {options.map(([key, text]) => (
        <button key={key} type="button" className={clsx('atlas-tag', isOn(key) && 'atlas-tag--on')} aria-pressed={isOn(key)} onClick={() => onPick(key)}>
          {text}
        </button>
      ))}
    </div>
  );
}

// The /search tabs, with each one's count for the current query. Arrow keys, Home and End move
// between them.
function Tabs({ id, tabs, tab, counts, onPick, panel }) {
  const onKeyDown = (event) => {
    const at = tabs.findIndex(([key]) => key === tab);
    const next = { ArrowRight: at + 1, ArrowLeft: at - 1, Home: 0, End: tabs.length - 1 }[event.key];
    if (next === undefined) return;
    event.preventDefault();
    const [key] = tabs[(next + tabs.length) % tabs.length];
    onPick(key);
    document.getElementById(`${id}-tab-${key}`)?.focus();
  };
  return (
    <div className={styles.tabs} role="tablist" aria-label="Show" onKeyDown={onKeyDown}>
      {tabs.map(([key, label]) => (
        <button key={key} id={`${id}-tab-${key}`} type="button" role="tab" className={styles.tab} aria-selected={key === tab}
          aria-controls={panel} tabIndex={key === tab ? 0 : -1} onClick={() => onPick(key)}>
          {label}{counts && <span className={styles.tabCount}>{counts[key].toLocaleString('en-GB')}</span>}
        </button>
      ))}
    </div>
  );
}

function Examples({ items, onPick, lead }) {
  return (
    <div className={styles.examples}>
      <p className={styles.examplesLead}>{lead}</p>
      <div className={styles.chips}>
        {items.map((q) => <button key={q} type="button" className="atlas-tag" onClick={() => onPick(q)}>{q}</button>)}
      </div>
    </div>
  );
}

function LinkOuts({ query }) {
  if (!query.trim()) return null;
  const links = mathlibLinks(query);
  return (
    <p className={styles.linkOuts}>
      Not found here? Search all of Mathlib in your browser:{' '}
      <Link href={links.docs}>Mathlib docs search ↗</Link>
      {' · '}
      <Link href={links.loogle}>Loogle ↗</Link>
    </p>
  );
}

export default function SiteSearch({ preset = 'all', autoFocus = false }) {
  const config = PRESETS[preset];
  const id = `atlas-search-${preset}`;
  const location = useLocation();
  const history = useHistory();
  // The tab and libraries are read from the address once in the browser, after hydration: the
  // prerendered page has the defaults.
  const [query, setQuery] = useState(() => readParams(location).query);
  const [tab, setTab] = useState('all');
  const [sources, setSources] = useState(() => new Set(LIBRARIES.map(([key]) => key)));
  const [restored, setRestored] = useState(false);
  useEffect(() => {
    const params = readParams(location, tabs);
    setTab(params.tab);
    setSources(params.sources);
    setRestored(true);
  }, []); // eslint-disable-line react-hooks/exhaustive-deps
  // The /search page runs the preset of its selected tab.
  const active = preset === 'all' ? tab : preset;
  const allSources = sources.size === LIBRARIES.length;
  const sourcesKey = [...sources].sort().join(',');
  const toggleSource = (key) => setSources((on) => {
    const next = new Set(on);
    if (next.has(key)) next.delete(key);
    else next.add(key);
    return next;
  });
  const debounced = useDebounced(query, 120);
  const inputRef = useRef(null);
  const resultsRef = useRef(null);
  const onResultKeys = useResultKeys(inputRef, resultsRef);

  const { siteConfig } = useDocusaurusContext();
  const { explorer, sections } = siteConfig.customFields;
  const tabs = tabsFor(sections);
  const papers = usePluginData('atlas-publications')?.papers || [];

  const [manifest, setManifest] = useState(null);
  const [wikiIndex, setWikiIndex] = useState(null);
  const [failed, setFailed] = useState(false);
  const site = useSearchSite(manifest, wikiIndex);
  const wikiIndexUrl = useBaseUrl('/wiki/index.json');
  const engine = engineFor(site.base);
  const [goals, setGoals] = useState(null);
  const [state, setState] = useState({ query: '', loading: false, result: null });
  const [area, setArea] = useState('all');
  const [shown, setShown] = useState(PAGE);
  const siteRoot = useBaseUrl('/');
  const [meaning, setMeaning] = useState({ state: 'off', table: null });
  const askMeaning = () => {
    setMeaning({ state: 'loading', table: null });
    loadMeaning(siteRoot)
      .then((table) => setMeaning({ state: 'on', table }))
      .catch(() => setMeaning({ state: 'error', table: null }));
  };

  // The manifest, the wiki snapshot's index (which results it has pages for), and the goals where
  // they are searched, load with the page.
  useEffect(() => {
    let live = true;
    Promise.all([engine.ready(), loadJson(wikiIndexUrl)])
      .then(([m, wiki]) => live && (setWikiIndex(wiki?.folders || {}), setManifest(m)))
      .catch(() => live && setFailed(true));
    if (sections.research && (preset === 'all' || preset === 'goals')) {
      engine.goals().then((g) => live && setGoals(g)).catch(() => live && setFailed(true));
    }
    return () => {
      live = false;
    };
  }, [engine, preset, wikiIndexUrl, sections.research]);

  // `/` or ⌘K / Ctrl+K puts the cursor in the search box.
  useEffect(() => {
    const onKey = (event) => {
      const typing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement?.tagName || '') || document.activeElement?.isContentEditable;
      if ((event.key === '/' && !typing) || (event.key.toLowerCase() === 'k' && (event.metaKey || event.ctrlKey))) {
        event.preventDefault();
        inputRef.current?.focus();
        inputRef.current?.select();
      }
    };
    window.addEventListener('keydown', onKey);
    return () => window.removeEventListener('keydown', onKey);
  }, []);

  // The state goes into the address, so a search can be shared and Back returns to it.
  useEffect(() => {
    if (!restored) return;
    const params = new URLSearchParams(location.search);
    const set = (key, value) => (value ? params.set(key, value) : params.delete(key));
    set('q', debounced.trim());
    set('in', preset === 'all' && tab !== 'all' ? tab : '');
    set('src', allSources ? '' : LIBRARIES.map(([key]) => key).filter((key) => sources.has(key)).join(','));
    const search = params.toString() ? `?${params}` : '';
    if (search !== location.search) history.replace({ pathname: location.pathname, search, hash: location.hash });
  }, [debounced, tab, sourcesKey, restored]); // eslint-disable-line react-hooks/exhaustive-deps

  useEffect(() => setShown(PAGE), [debounced, area]);

  // The engine runs for the presets that read the shards; on /search, once for every tab.
  useEffect(() => {
    const q = debounced.trim();
    if (!manifest || preset === 'goals' || !q) {
      setState({ query: q, loading: false, result: null });
      return undefined;
    }
    let live = true;
    setState((s) => ({ ...s, loading: true }));
    // Learn puts explanations first: topics, then the pages the wiki shows in full.
    const explanationsFirst = (r) => (r.kind === 'topic' ? 1.35 : 1) * (r.kind !== 'decl' && site.inWiki(r) ? 1.15 : 1);
    const libraries = allSources ? null : [...sources];
    const options = {
      all: { scope: 'all', graphLimit: 20, leanLimit: 15, libraries, boost: explanationsFirst },
      learn: { scope: 'graph', graphLimit: 20, boost: explanationsFirst },
      lean: { scope: 'lean', leanLimit: 15, libraries },
    }[preset];
    engine.search(q, options)
      .then((result) => live && setState({ query: q, loading: false, result }))
      .catch(() => live && (setFailed(true), setState({ query: q, loading: false, result: null })));
    return () => {
      live = false;
    };
  }, [debounced, manifest, preset, sourcesKey, engine, site]); // eslint-disable-line react-hooks/exhaustive-deps

  // Big goals, papers and the hand-picked problems are searched here, in the page.
  const lists = useMemo(() => {
    const goalItems = (goals || []).map((g) => ({
      ...g,
      text: `${g.title} ${g.label} ${g.collection} ${site.fieldTitle(g.field) || ''} ${g.lean.join(' ')}`,
      meaningText: g.title,
    }));
    const curated = (sections.research ? researchProblems : []).map((p) => ({
      kind: 'goal',
      curated: true,
      title: p.title,
      question: p.question,
      url: researchProblemUrl(explorer, p.slug),
      text: `${p.title} ${p.question} open research problem`,
    }));
    const paperItems = papers.map((p) => ({
      kind: 'paper',
      slug: p.slug,
      title: p.title,
      area: p.area,
      teaser: p.teaser,
      text: `${p.title} ${p.area || ''} ${p.authors || ''} ${(p.tags || []).join(' ')} ${p.teaser || ''} ${p.summary || ''}`,
    }));
    return { goalItems, curated, paperItems };
  }, [goals, papers, explorer, site, sections.research]);

  const stop = engine.stop || new Set();
  const q = debounced.trim();
  const areaFields = useMemo(() => {
    if (area === 'all') return null;
    return new Set(site.areas.find((a) => a.title === area)?.fields || []);
  }, [area, site.areas]);

  const goalHits = useMemo(() => {
    if (!goals) return [];
    let items = lists.goalItems;
    if (q && meaning.table && active === 'goals') {
      // Words and meaning together: a shared word counts, and so does a close meaning.
      const lexical = new Map(searchList(items, q, stop, { scores: true }));
      const near = meaningScores(items, q, meaning.table);
      items = items
        .map((g) => [g, (lexical.get(g) || 0) + 5 * Math.max(0, (near.get(g) || 0) - 0.25)])
        .filter(([g, score]) => score > 0 && (lexical.has(g) || (near.get(g) || 0) >= 0.4))
        .sort((a, b) => b[1] - a[1])
        .map(([g]) => g);
    } else if (q) {
      items = searchList(items, q, stop);
    }
    if (areaFields) items = items.filter((g) => areaFields.has(g.field));
    return items;
  }, [goals, q, lists, areaFields, stop, meaning.table, active]);
  const curatedHits = useMemo(() => (q ? searchList(lists.curated, q, stop) : []), [q, lists, stop]);
  const paperHits = useMemo(() => (q ? searchList(lists.paperItems, q, stop) : []), [q, lists, stop]);

  const hintId = `${id}-hint`;
  const resultsId = `${id}-results`;
  const parsed = q ? analyse(q, stop) : null;
  const mode = active === 'goals' ? (q ? 'Matching words in the problems’ titles, collections and Lean names.' : '')
    : active === 'papers' ? (q ? 'Matching words in the papers’ titles, authors, topics and summaries.' : '')
    : parsed?.name ? 'Looking up a Lean name, exactly and by prefix.'
    : parsed?.pattern ? 'Matching a statement pattern by the names and symbols in it.'
      : q ? 'Matching words, with prefixes and small misspellings.' : '';

  let status = '';
  let body = null;
  const result = state.query === q ? state.result : null;
  const loading = q && (!manifest || state.loading || (preset !== 'goals' && !result && !failed));
  const counts = preset === 'all' && q && result && (goals || !sections.research) && (() => {
    const c = {
      learn: result.totals.graph,
      goals: goalHits.length + curatedHits.length,
      lean: result.totals.lean,
      papers: paperHits.length,
      map: result.totals.graph,
    };
    return { all: c.learn + c.goals + c.lean + c.papers, ...c };
  })();

  if (failed) {
    status = 'Search is unavailable: the index could not be loaded.';
    body = <p className={styles.empty}>Search is unavailable right now. Browse the <Link to="/wiki">wiki</Link> or the <Link to="/explorer">map</Link> instead.</p>;
  } else if (active === 'goals') {
    const list = goalHits.slice(0, shown);
    status = !goals ? 'Loading the open problems…'
      : `${plural(goalHits.length + curatedHits.length, 'problem')}${q ? ` for “${q}”` : ''}${area !== 'all' ? ` in ${area}` : ''}.`;
    body = goals && (
      <>
        {list.length === 0 && curatedHits.length === 0 ? (
          <p className={styles.empty}>No open problem matches{q ? ` “${q}”` : ''}{area !== 'all' ? ` in ${area}` : ''}. Try other words{area !== 'all' ? ' or all areas' : ''}.</p>
        ) : (
          <ol className={styles.list}>
            {curatedHits.map((r) => <Item key={r.title} record={r} site={site} />)}
            {list.map((r) => <Item key={r.node} record={r} site={site} />)}
          </ol>
        )}
        {goalHits.length > shown && (
          <p className={styles.more}>
            <button type="button" className="button button--secondary button--sm" onClick={() => setShown((n) => n + PAGE)}>
              Show {Math.min(PAGE, goalHits.length - shown)} more
            </button>
          </p>
        )}
      </>
    );
  } else if (active === 'papers') {
    status = q ? `${plural(paperHits.length, 'paper')} for “${q}”.` : '';
    body = q && (paperHits.length
      ? <ol className={styles.list}>{paperHits.map((r) => <Item key={r.slug} record={r} site={site} />)}</ol>
      : <p className={styles.empty}>No paper matches “{q}”. Browse all the <Link to="/publications">publications</Link>.</p>);
  } else if (!q) {
    body = config.examples && <Examples items={config.examples} onPick={(x) => { setQuery(x); inputRef.current?.focus(); }}
      lead={manifest ? 'Start typing, or try one of these:' : 'Loading the index…'} />;
  } else if (loading) {
    status = 'Searching…';
  } else if (result) {
    body = renderResults();
  }

  function renderResults() {
    const { graph, lean, totals, fuzzy, partial } = result;
    const notes = [];
    if (fuzzy.length) notes.push(`Including near spellings: ${fuzzy.slice(0, 4).join(', ')}.`);
    if (partial) notes.push('No result has every word; these have most of them.');
    const note = notes.length ? <p className={styles.note}>{notes.join(' ')}</p> : null;

    if (active === 'learn' || active === 'map') {
      status = graph.length ? `${plural(totals.graph, 'match', 'matches')} for “${q}”.` : `No page matches “${q}”.`;
      return (
        <>
          {note}
          {graph.length ? <ol className={styles.list}>{graph.map((r) => <Item key={r.doc} record={r} site={site} target={active === 'map' ? 'map' : 'wiki'} />)}</ol>
            : <p className={styles.empty}>No topic or result matches “{q}”. Check the spelling or try fewer words.</p>}
          {preset === 'learn' && (
            <p className={styles.more}>
              <Link to={site.page('/search', q)}>Search everything for “{q}{sections.research ? '”: open problems, Lean, the map →' : '”: Lean, the map →'}</Link>
            </p>
          )}
        </>
      );
    }
    if (active === 'lean') {
      status = lean.length
        ? `${plural(totals.lean, 'declaration')} ${totals.lean === 1 ? 'matches' : 'match'} “${q}”.`
        : `No declaration matches “${q}”.`;
      return (
        <>
          {note}
          {lean.length ? <ol className={styles.list}>{lean.map((r) => <Item key={r.doc} record={r} site={site} />)}</ol>
            : <p className={styles.empty}>No Atlas-Lean or Mathlib declaration in the index matches “{q}”.</p>}
          <LinkOuts query={q} />
        </>
      );
    }

    // The global page: four groups, by what the reader wants, from the first results of each kind.
    const learn = graph.slice(0, 5);
    const learnDocs = new Set(learn.map((r) => r.doc));
    const map = graph.slice(0, 10).filter((r) => r.kind === 'result' && !learnDocs.has(r.doc)).slice(0, 5);
    const leanFirst = lean.slice(0, 5);
    // A Lean name finds the goals stated with it; other queries need every word to match.
    const raw = result.query.raw.toLowerCase();
    const goalMatches = result.query.name
      ? (goals || []).filter((g) => g.lean.some((n) => n.toLowerCase().includes(raw)))
      : searchList(lists.goalItems, q, stop, { strict: true });
    const strictList = (items) => (result.query.name ? [] : searchList(items, q, stop, { strict: true }));
    const goalList = [...strictList(lists.curated), ...goalMatches.slice(0, 3), ...strictList(lists.paperItems).slice(0, 2)];
    const groups = {
      learn: learn.length > 0 && (
        <Group key="learn" id={`${id}-learn`} title="To learn" lead="Explanations in the wiki."
          more={{ to: site.page('/wiki', q), label: 'More in Learn' }}>
          {learn.map((r) => <Item key={r.doc} record={r} site={site} />)}
        </Group>
      ),
      goals: goalList.length > 0 && (
        <Group key="goals" id={`${id}-goals`} title="Big goals" lead="Open problems, and the papers they led to."
          total={goalMatches.length > 3 ? goalMatches.length : 0} more={{ to: site.page('/open-problems', q), label: 'More in Research' }}>
          {goalList.map((r) => <Item key={r.node || r.slug || r.title} record={r} site={site} />)}
        </Group>
      ),
      lean: leanFirst.length > 0 && (
        <Group key="lean" id={`${id}-lean`} title="In Lean" lead="Declarations in Atlas-Lean and Mathlib."
          total={totals.lean > leanFirst.length ? totals.lean.toLocaleString('en-GB') : 0}
          more={sections.build ? { to: site.page('/build', q), label: 'More in Use ATLAS' } : { to: `${site.page('/search', q)}${q ? '&' : '?'}in=lean`, label: 'More in Lean' }}>
          {leanFirst.map((r) => <Item key={r.doc} record={r} site={site} />)}
        </Group>
      ),
      map: map.length > 0 && (
        <Group key="map" id={`${id}-map`} title="On the map" lead="Where results sit in the graph."
          more={{ to: '/explorer', label: 'Open the map' }}>
          {map.map((r) => <Item key={r.doc} record={r} site={site} target="map" />)}
        </Group>
      ),
    };
    const order = result.query.name ? ['lean', 'learn', 'goals', 'map'] : ['learn', 'goals', 'lean', 'map'];
    const shownGroups = order.map((k) => groups[k]).filter(Boolean);
    const count = learn.length + goalList.length + leanFirst.length + map.length;
    status = count ? `Results for “${q}”, by what you may want.` : `Nothing matches “${q}”.`;
    return (
      <>
        {note}
        {shownGroups.length ? shownGroups : (
          <p className={styles.empty}>Nothing in ATLAS matches “{q}”. Check the spelling, try fewer words, or search Mathlib below.</p>
        )}
        <LinkOuts query={q} />
      </>
    );
  }

  return (
    <div className={styles.search}>
      <form role="search" className={styles.form} onSubmit={(event) => event.preventDefault()}>
        <label htmlFor={id} className="sr-only">{config.label}</label>
        <div className={styles.field}>
          <svg className={styles.icon} viewBox="0 0 24 24" aria-hidden="true"><circle cx="11" cy="11" r="7" /><path d="m20 20-4-4" /></svg>
          <input
            ref={inputRef}
            id={id}
            type="search"
            className={styles.input}
            value={query}
            placeholder={config.placeholder}
            autoComplete="off"
            autoCapitalize="off"
            spellCheck={false}
            maxLength={200}
            autoFocus={autoFocus}
            aria-describedby={mode ? hintId : undefined}
            aria-controls={resultsId}
            aria-keyshortcuts="/ Control+K Meta+K"
            onChange={(event) => setQuery(event.target.value)}
            onKeyDown={(event) => {
              if (event.key === 'Escape' && query) {
                event.preventDefault();
                setQuery('');
              } else if (event.key === 'ArrowDown' || event.key === 'Enter') {
                const first = resultsRef.current?.querySelector('[data-result-link]');
                if (first && (event.key === 'ArrowDown' || debounced === query)) {
                  event.preventDefault();
                  if (event.key === 'Enter') first.click();
                  else first.focus();
                }
              }
            }}
          />
          {query && (
            <button type="button" className={styles.clear} aria-label="Clear the search" onClick={() => { setQuery(''); inputRef.current?.focus(); }}>
              <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 6l12 12M18 6 6 18" /></svg>
            </button>
          )}
        </div>
        {mode && <p id={hintId} className={styles.hint}>{mode}</p>}
      </form>
      {preset === 'all' && <Tabs id={id} tabs={tabs} tab={tab} counts={counts} onPick={setTab} panel={resultsId} />}
      {active === 'goals' && (
        <>
          <Chips label="Area" isOn={(key) => key === area} onPick={setArea}
            options={[['all', 'All areas'], ...site.areas.map((a) => [a.title, a.title])]} />
          <p className={styles.meaning}>
            {meaning.state === 'off' && (
              <button type="button" className="button button--link button--sm" onClick={askMeaning}>
                Also match by meaning (downloads 4 MB)
              </button>
            )}
            {meaning.state === 'loading' && 'Loading matching by meaning…'}
            {meaning.state === 'on' && 'Matching by words and by meaning.'}
            {meaning.state === 'error' && 'Matching by meaning is unavailable; words still match.'}
          </p>
        </>
      )}
      {active === 'lean' && <Chips label="Libraries" isOn={(key) => sources.has(key)} onPick={toggleSource} options={LIBRARIES} />}
      <p role="status" aria-live="polite" className={styles.status}>{status}</p>
      {/* eslint-disable-next-line jsx-a11y/no-static-element-interactions */}
      <div id={resultsId} ref={resultsRef} onKeyDown={onResultKeys}
        {...(preset === 'all' ? { role: 'tabpanel', 'aria-labelledby': `${id}-tab-${tab}` } : {})}>
        {body}
      </div>
    </div>
  );
}
