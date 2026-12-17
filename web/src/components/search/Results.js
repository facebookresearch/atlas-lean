/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Link from '@docusaurus/Link';
import clsx from 'clsx';
import { InlineMarkdown } from '../wiki/WikiMarkdown';
import { stageOf } from '../wiki/wikiData';
import wikiStyles from '../wiki/Wiki.module.css';
import styles from './Search.module.css';
import useSections from '../../sections';

// Lean status as the data states it: the map's stages (named as on the wiki), and three facts
// read from the Lean source: `theorem_wanted`, `sorry` and `@[deprecated]`.
const SOURCE_FACTS = {
  wanted: ['Proof wanted', 'ready'],
  sorry: ['Uses sorry', 'waiting'],
  deprecated: ['Deprecated', 'planned'],
};

export function StatusChip({ code }) {
  if (!code) return null;
  const [label, tone] = SOURCE_FACTS[code] || [stageOf(code).label, stageOf(code).tone];
  return <span className={clsx(wikiStyles.chip, wikiStyles[tone], styles.chip)}>{label}</span>;
}

const KIND_LABELS = {
  theorem: 'Theorem', def: 'Definition', abbrev: 'Abbreviation', structure: 'Structure',
  class: 'Class', inductive: 'Inductive type', axiom: 'Axiom', alias: 'Alias', wanted: 'Theorem',
};

// Where a record's links go. `site` is useSearchSite().
function Actions({ children }) {
  const items = React.Children.toArray(children).filter(Boolean);
  if (!items.length) return null;
  return <p className={styles.actions}>{items}</p>;
}

function Kicker({ children }) {
  const items = React.Children.toArray(children).filter(Boolean);
  return <p className={styles.kicker}>{items.map((item, i) => <React.Fragment key={i}>{i > 0 && <span aria-hidden="true"> · </span>}{item}</React.Fragment>)}</p>;
}

// The first link of each result is its main link: the arrow keys move between them.
function MainLink({ to, href, children, label }) {
  return (
    <Link to={to} href={href} className={styles.mainLink} data-result-link="" aria-label={label}>
      {children}
    </Link>
  );
}

function NodeLink({ site, id }) {
  const page = site.node(id);
  return page && <Link {...page}>{page.to ? 'Wiki page' : 'Page on GitHub'}</Link>;
}

export function GraphItem({ record, site, target = 'wiki' }) {
  const topic = record.kind === 'topic';
  const field = site.fieldTitle(record.field);
  const folder = topic ? null : site.folderTitle(record);
  const page = site.node(record.id, topic);
  const mapLink = site.map(record.id, topic);
  return (
    <li className={styles.item}>
      <Kicker>{topic ? 'Topic' : record.caption || 'Result'}{field}{folder}</Kicker>
      <h3 className={styles.title}>
        <MainLink {...(target === 'map' || !page ? { to: mapLink } : page)}><InlineMarkdown>{record.title}</InlineMarkdown></MainLink>
      </h3>
      {!topic && (record.status || record.lean) && (
        <p className={styles.meta}>
          <StatusChip code={record.status} />
          {record.lean && <code className={styles.name}>{record.lean}</code>}
        </p>
      )}
      <Actions>
        {page && target === 'map' && <Link key="w" {...page}>{page.to ? 'Read in the wiki' : 'Read it on GitHub'}</Link>}
        {page && target !== 'map' && <Link key="m" to={mapLink}>See it on the map</Link>}
      </Actions>
    </li>
  );
}

export function DeclItem({ record, site }) {
  const lib = record.library;
  const source = site.source(record);
  const docs = site.docs(record);
  const main = source || docs || site.findInRepo(record);
  return (
    <li className={styles.item}>
      <Kicker>{lib.title}{KIND_LABELS[record.declKind]}</Kicker>
      <h3 className={clsx(styles.title, styles.declTitle)}>
        <MainLink href={main} label={`${record.name}, ${source ? 'source' : 'search'} on GitHub`}>
          <code>{record.name}</code>
        </MainLink>
      </h3>
      {(record.status || record.title) && (
        <p className={styles.meta}>
          <StatusChip code={record.status} />
          {record.title && <span className={styles.onGraph}><InlineMarkdown>{record.title}</InlineMarkdown></span>}
        </p>
      )}
      {record.sig && <pre className={styles.sig}><code>{record.sig}</code></pre>}
      {record.docstring && <p className={styles.doc}><InlineMarkdown>{record.docstring}</InlineMarkdown></p>}
      <Actions>
        {source && <Link key="s" href={source}>Source</Link>}
        {docs && <Link key="d" href={docs}>Mathlib docs</Link>}
        {!source && !docs && <Link key="f" href={site.findInRepo(record)}>Find it on GitHub</Link>}
        {record.node && <NodeLink key="w" site={site} id={record.node} />}
        {record.node && <Link key="m" to={site.map(record.node)}>On the map</Link>}
      </Actions>
    </li>
  );
}

export function GoalItem({ record, site }) {
  const { has } = useSections();
  if (record.curated) {
    return (
      <li className={styles.item}>
        <Kicker>Open research problem</Kicker>
        <h3 className={styles.title}><MainLink href={record.url}>{record.title}</MainLink></h3>
        <p className={styles.doc}>{record.question}</p>
      </li>
    );
  }
  return (
    <li className={styles.item}>
      <Kicker>{record.label}{site.fieldTitle(record.field)}</Kicker>
      <h3 className={styles.title}>
        <MainLink {...site.node(record.node)}><InlineMarkdown>{record.title}</InlineMarkdown></MainLink>
      </h3>
      {record.lean.length > 0 && (
        <p className={styles.meta}>
          {record.lean.map((name) => <code key={name} className={styles.name}>{name}</code>)}
        </p>
      )}
      <Actions>
        <Link key="m" to={site.map(record.node)}>See it on the map</Link>
        {record.lean[0] && has.build && <Link key="l" to={site.page('/build', record.lean[0])}>In Lean</Link>}
      </Actions>
    </li>
  );
}

export function PaperItem({ record }) {
  return (
    <li className={styles.item}>
      <Kicker>Paper{record.area}</Kicker>
      <h3 className={styles.title}><MainLink to={`/publications/${record.slug}`}>{record.title}</MainLink></h3>
      {record.teaser && <p className={styles.doc}>{record.teaser}</p>}
    </li>
  );
}

export function Item({ record, site, target }) {
  switch (record.kind) {
    case 'decl':
      return <DeclItem record={record} site={site} />;
    case 'goal':
      return <GoalItem record={record} site={site} />;
    case 'paper':
      return <PaperItem record={record} />;
    default:
      return <GraphItem record={record} site={site} target={target} />;
  }
}
