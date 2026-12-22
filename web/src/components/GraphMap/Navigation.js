/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useCallback, useEffect, useRef, useState } from 'react';
import clsx from 'clsx';
import { STAGES, coverage, number, stageLabel } from './stages';
import styles from './styles.module.css';

// A folding section of the Navigation panel.
function Section({ title, open, onToggle, children }) {
  return (
    <section className={styles.section}>
      <h2 className={styles.sectionHead}>
        <button type="button" aria-expanded={open} onClick={onToggle}>{title}</button>
      </h2>
      {open && <div className={styles.sectionBody}>{children}</div>}
    </section>
  );
}

// Where the selection is: the whole graph, then each part down to it.
function Trail({ map, selection }) {
  const steps = [{ id: null, title: 'The Graph of all Maths' }, ...selection.chain];
  if (selection.kind !== 'root') steps.push({ id: selection.id, title: selection.title });
  return (
    <nav className={styles.trail} aria-label="Where the selection is">
      <ol>
        {steps.map((step, index) => (
          <li key={step.id || 'root'}>
            {index === steps.length - 1 ? (
              <span aria-current="location">{step.title}</span>
            ) : (
              <button type="button" onClick={() => map.goTo(step.id)}>{step.title}</button>
            )}
          </li>
        ))}
      </ol>
    </nav>
  );
}

// The outline: the areas, each part opening onto the parts in it. One Tab stop: the arrow keys move between rows,
// Right opens a row and Left closes it or goes to its parent, Enter goes to the row's part on the map.
function Outline({ map, selection }) {
  const [rows, setRows] = useState(new Map());
  const [open, setOpen] = useState(new Set());
  const [focus, setFocus] = useState(null);
  const tree = useRef(null);
  const load = useCallback((id) => {
    map.children(id).then((list) => setRows((prev) => new Map(prev).set(id || '', list)));
  }, [map]);
  useEffect(() => load(null), [load]);
  // The selection's chain opens, so its row shows.
  const chainKey = selection.chain.map((step) => step.id).join('|');
  useEffect(() => {
    if (!selection.chain.length) return;
    setOpen((prev) => {
      const next = new Set(prev);
      selection.chain.forEach((step) => next.add(step.id));
      return next;
    });
    selection.chain.forEach((step) => load(step.id));
  }, [chainKey, load]); // eslint-disable-line react-hooks/exhaustive-deps

  const visible = [];
  const walk = (parent, level) => {
    (rows.get(parent || '') || []).forEach((row) => {
      visible.push({ ...row, level, parent });
      if (open.has(row.id)) walk(row.id, level + 1);
    });
  };
  walk(null, 1);
  const current = selection.kind === 'result' ? selection.chain[selection.chain.length - 1]?.id : selection.id;
  const focused = visible.find((row) => row.id === focus) ? focus : (visible.find((row) => row.id === current) || visible[0] || {}).id;

  const toggle = (row, to) => {
    const willOpen = to === undefined ? !open.has(row.id) : to;
    setOpen((prev) => {
      const next = new Set(prev);
      if (willOpen) next.add(row.id); else next.delete(row.id);
      return next;
    });
    if (willOpen && !rows.has(row.id)) load(row.id);
  };
  const move = (id) => {
    setFocus(id);
    requestAnimationFrame(() => tree.current?.querySelector(`[data-row="${CSS.escape(id)}"]`)?.focus());
  };
  const onKeyDown = (event) => {
    const at = visible.findIndex((row) => row.id === focused);
    const row = visible[at];
    if (!row) return;
    const has = row.parts > 0;
    let handled = true;
    if (event.key === 'ArrowDown') move(visible[Math.min(visible.length - 1, at + 1)].id);
    else if (event.key === 'ArrowUp') move(visible[Math.max(0, at - 1)].id);
    else if (event.key === 'Home') move(visible[0].id);
    else if (event.key === 'End') move(visible[visible.length - 1].id);
    else if (event.key === 'ArrowRight') {
      if (has && !open.has(row.id)) toggle(row, true);
      else if (has && visible[at + 1]?.parent === row.id) move(visible[at + 1].id);
    } else if (event.key === 'ArrowLeft') {
      if (open.has(row.id)) toggle(row, false);
      else if (row.parent) move(row.parent);
    } else if (event.key === 'Enter' || event.key === ' ') map.goTo(row.id);
    else handled = false;
    if (handled) {
      event.preventDefault();
      event.stopPropagation();
    }
  };
  return (
    <ul className={styles.tree} role="tree" aria-label="Areas and parts" ref={tree} onKeyDown={onKeyDown}>
      {visible.map((row) => (
        <li
          key={row.id}
          role="treeitem"
          aria-level={row.level}
          aria-expanded={row.parts > 0 ? open.has(row.id) : undefined}
          aria-selected={row.id === current}
          data-row={row.id}
          tabIndex={row.id === focused ? 0 : -1}
          className={clsx(styles.treeRow, row.id === current && styles.treeCurrent)}
          style={{ '--level': row.level - 1 }}
          onFocus={() => setFocus(row.id)}
          onClick={() => {
            setFocus(row.id);
            map.goTo(row.id);
          }}>
          <span
            className={clsx(styles.twisty, row.parts > 0 && open.has(row.id) && styles.twistyOpen, !row.parts && styles.twistyLeaf)}
            aria-hidden="true"
            onClick={(event) => {
              event.stopPropagation();
              toggle(row);
            }}
          />
          <span className={styles.treeName}>{row.title}</span>
          <span className={styles.treePct}>{row.percent}%</span>
        </li>
      ))}
    </ul>
  );
}

function Counts({ counts }) {
  const total = STAGES.reduce((sum, stage) => sum + (counts[stage.id] || 0), 0) || 1;
  return (
    <>
      <div className={styles.stack} role="img" aria-label={STAGES.map((s) => `${number(counts[s.id])} ${s.label.toLowerCase()}`).join(', ')}>
        {STAGES.map((stage) => (counts[stage.id] ? (
          <i key={stage.id} className={styles[`stage-${stage.id}`]} style={{ flexGrow: counts[stage.id] / total }} />
        ) : null))}
      </div>
      <ul className={styles.counts}>
        {STAGES.map((stage) => (
          <li key={stage.id}>
            <span className={clsx(styles.dot, styles[`stage-${stage.id}`])} aria-hidden="true" />
            {stage.label}
            <b>{number(counts[stage.id])}</b>
          </li>
        ))}
      </ul>
    </>
  );
}

// The selection's figures: a part's (or the whole graph's) share proved, size, what is ready and coverage; a result's
// stage, links and place.
function Statistics({ selection, whole }) {
  const wholeLine = whole && selection.kind !== 'root' && (
    <p className={styles.statsWhole}>Whole graph: {whole.percent}% proved · {number(whole.counts.progress)} ready to work on</p>
  );
  if (selection.kind === 'result') {
    const topic = selection.chain[selection.chain.length - 1];
    const part = selection.chain[selection.chain.length - 2];
    return (
      <>
        <p className={styles.statsHead}>{selection.title}</p>
        <dl className={styles.facts}>
          <dt>Stage</dt>
          <dd><span className={clsx(styles.swatch, styles[`stage-${selection.stage}`])} aria-hidden="true" />{selection.status || stageLabel(selection.stage)}</dd>
          <dt>Depends on</dt><dd>{number(selection.uses)} {selection.uses === 1 ? 'result' : 'results'}</dd>
          <dt>Used by</dt><dd>{number(selection.usedBy)} {selection.usedBy === 1 ? 'result' : 'results'}</dd>
          <dt>Depth</dt><dd>{selection.chain.length + 1}</dd>
          {topic && <><dt>Topic</dt><dd>{topic.title}</dd></>}
          {part && <><dt>Part</dt><dd>{part.title}</dd></>}
        </dl>
        {selection.home && <p className={styles.statsWhole}>{selection.home.title}: {selection.home.percent}% proved</p>}
        {wholeLine}
      </>
    );
  }
  const { summary, counts } = selection;
  return (
    <>
      <p className={styles.statsHead}>{selection.title}</p>
      <div className={styles.figs}>
        <div className={clsx(styles.fig, styles.figBig)}><b>{selection.percent}%</b><span>fully proved</span></div>
        <div className={styles.fig}><b>{number(summary.results)}</b><span>results</span></div>
        <div className={styles.fig}><b>{number(counts.progress)}</b><span>ready to work on</span></div>
        <div className={styles.fig}><b>{coverage(summary, counts)}%</b><span>coverage</span></div>
      </div>
      <Counts counts={counts} />
      {wholeLine}
    </>
  );
}

const Arrow = ({ cls }) => (
  <svg className={styles.sample} viewBox="0 0 24 10" aria-hidden="true">
    <line x1="1" y1="5" x2="16" y2="5" className={cls} />
    <path d="M15,1 L23,5 L15,9 z" className={cls} />
  </svg>
);

// Display › Sources: the projects scripts/refresh-sources.py tells apart, in its order, as the legend names them.
const SOURCES = [['mathlib', 'Mathlib'], ['tauceti', 'Tau Ceti'], ['anthropic', 'Anthropic'], ['formal-conjectures', 'Formal Conjectures'], ['avocado', 'Avocado'], ['other', 'Another project']];

// The legend; with Syllabus on, the links between parts it draws at rest, beside the picked part's arrows; with Sources
// on, the strip along each box's top and the share after its title, and the projects' colours.
function Legend({ syllabus, sources }) {
  return (
    <>
      <ul className={styles.legend}>
        {STAGES.map((stage) => (
          <li key={stage.id}>
            <span className={styles.legendMark}><span className={clsx(styles.swatch, styles[`stage-${stage.id}`])} /></span>
            <span className={styles.legendText}>{stage.label}<small>{stage.desc}</small></span>
          </li>
        ))}
        <li>
          <span className={styles.legendMark}><Arrow cls={styles.sampleLink} /></span>
          {syllabus ? (
            <span className={styles.legendText}>A picked part, to what uses it<small>From what is used to what uses it, thicker for more results.</small></span>
          ) : (
            <span className={styles.legendText}>Depends on, used by<small>For the selected part: from what is used to what uses it, thicker for more results.</small></span>
          )}
        </li>
        {syllabus && (
          <li>
            <span className={styles.legendMark}><Arrow cls={styles.samplePart} /></span>
            <span className={styles.legendText}>The parts a part uses most, to it<small>Inside an open part laid out by Syllabus: prerequisites above, what uses them below.</small></span>
          </li>
        )}
        <li>
          <span className={styles.legendMark}><Arrow cls={styles.sampleRoute} /></span>
          <span className={styles.legendText}>Between results<small>Inside a part, from a result to what uses it; dashed when only its proof uses it.</small></span>
        </li>
        {sources && (
          <li>
            <span className={styles.legendMark}><span className={styles.sourcesSample} /></span>
            <span className={styles.legendText}>Sources<small>Along a box's top: each other project's share of its results, in its colour; empty when none comes from another project. After its title: the share of its results whose Lean comes from another project.</small></span>
          </li>
        )}
        {sources && SOURCES.map(([id, label]) => (
          <li key={id}>
            <span className={styles.legendMark}><span className={styles.swatch} style={{ '--stage-fill': `var(--pm-source-${id})`, '--stage-line': `var(--pm-source-${id})` }} /></span>
            <span className={styles.legendText}>{label}</span>
          </li>
        ))}
      </ul>
      <p className={styles.legendNote}>Box size follows the number of results. Boxes nest: area › part › topic › result.</p>
    </>
  );
}

// A segmented On · Off choice.
function Radio({ label, value, onChange }) {
  const choose = (next) => onChange(next);
  const id = `graph-${label.toLowerCase().replace(/\s+/g, '-')}`;
  return (
    <div className={styles.option}>
      <span id={id}>{label}</span>
      <div
        className={styles.radio}
        role="radiogroup"
        aria-labelledby={id}
        onKeyDown={(event) => {
          if (!/^Arrow/.test(event.key)) return;
          event.preventDefault();
          choose(!value);
          requestAnimationFrame(() => event.currentTarget.querySelector('[aria-checked="true"]')?.focus());
        }}>
        {[[true, 'On'], [false, 'Off']].map(([on, text]) => (
          <button type="button" role="radio" key={text} aria-checked={value === on} tabIndex={value === on ? 0 : -1} onClick={() => choose(on)}>
            {text}
          </button>
        ))}
      </div>
    </div>
  );
}

const SECTIONS = ['Navigate', 'Statistics', 'Legend', 'Display'];
// Open at first: all but the outline.
const OPEN_AT_FIRST = ['Statistics', 'Legend', 'Display'];

// The Navigation panel's contents: Navigate (folded at first), Statistics, Legend and Display.
export default function Navigation({ map, view, whole, display, onDisplay }) {
  const [opened, setOpened] = useState(() => new Set(OPEN_AT_FIRST));
  const toggle = (name) => setOpened((prev) => {
    const next = new Set(prev);
    if (next.has(name)) next.delete(name); else next.add(name);
    return next;
  });
  const selection = view?.selection;
  if (!selection) return null;
  const body = {
    Navigate: <><Trail map={map} selection={selection} /><Outline map={map} selection={selection} /></>,
    Statistics: <Statistics selection={selection} whole={whole} />,
    Legend: <Legend syllabus={display.syllabus} sources={display.sources} />,
    Display: (
      <>
        <Radio label="Edges" value={display.edges} onChange={(edges) => onDisplay({ edges })} />
        <Radio label="Progress tint" value={display.bands} onChange={(bands) => onDisplay({ bands })} />
        <Radio label="Syllabus" value={display.syllabus} onChange={(syllabus) => onDisplay({ syllabus })} />
        <Radio label="Sources" value={display.sources} onChange={(sources) => onDisplay({ sources })} />
      </>
    ),
  };
  return SECTIONS.map((name) => (
    <Section key={name} title={name} open={opened.has(name)} onToggle={() => toggle(name)}>{body[name]}</Section>
  ));
}

// The panel's footer: the selection's README on GitHub at the map's data commit, and that commit.
export function SourceLine({ selection, repo, snapshot }) {
  const encode = (id) => id.split('/').map(encodeURIComponent).join('/');
  const root = `${repo}/blob/${snapshot.commit}/${snapshot.pages_root}`;
  let readme = `${root}/README.md`;
  if (selection?.kind === 'part') readme = `${root}/${encode(selection.id)}/README.md`;
  else if (selection?.kind === 'result') readme = `${root}/${encode(selection.id)}.md`;
  return (
    <p className={styles.source}>
      <a href={readme} target="_blank" rel="noopener noreferrer">README on GitHub</a>
      <span aria-hidden="true">·</span>
      <a href={`${repo}/tree/${snapshot.commit}`} target="_blank" rel="noopener noreferrer" title="The map's data commit">
        <code>{snapshot.commit.slice(0, 7)}</code>
      </a>
    </p>
  );
}
