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
import { Label } from './Cards';

export function Status({ paper }) {
  const formalized = paper.status === 'formalized';
  return <Label accent={formalized}>{formalized ? '● Formalized in Lean' : '○ Lean coming'}</Label>;
}

// "Model 2.0 (reasoning mode)" -> "Model 2.0"
const shortModel = (m) => (m || '').replace(/\s*\(.*\)\s*$/, '');

// Combine model names on cards; keep role-by-role credits on the paper page.
export function Models({ paper, full = false }) {
  const m = paper.models || {};
  if (!m.paper && !m.formalization) return null;
  const names = [...new Set([m.paper, m.formalization].filter(Boolean).map(shortModel))];
  const roles = full
    ? [['Paper', m.paper], ['Lean', m.formalization]].filter(([, name]) => name)
    : [[names.length === 1 ? 'AI model' : 'AI models', names.join(', ')]];
  return (
    <span className="atlas-models">
      {roles.map(([role, name]) => (
        <span key={role} className="atlas-model"><span className="atlas-model__k">{role}</span>{name}</span>
      ))}
    </span>
  );
}

export function Tags({ tags = [], active, onPick }) {
  return (
    <div className="atlas-tags">
      {tags.map((t) => onPick
        ? <button key={t} type="button" className={clsx('atlas-tag', t === active && 'atlas-tag--on')} onClick={() => onPick(t === active ? null : t)}>{t}</button>
        : <Link key={t} className="atlas-tag" to={`/publications?tag=${encodeURIComponent(t)}`}>{t}</Link>)}
    </div>
  );
}

export function ContributionRow({ paper }) {
  const contributor = paper.formalized_by || paper.authors;
  const { pdf, interactive, lean } = paper.links || {};
  const action = (pdf || interactive)
    ? (lean ? 'Read the paper and see its Lean' : 'Read the paper')
    : (lean ? 'Browse the Lean' : 'See what the paper found');
  const summary = paper.summary || paper.teaser;

  return (
    <article className="atlas-card atlas-paper-row">
      <p className="atlas-paper-row__type">Research paper{paper.area && ` · ${paper.area}`}</p>
      <h3 className="atlas-card__title">{paper.title}</h3>
      {summary && <p className="atlas-paper-row__summary">{summary}</p>}
      {contributor && (
        <p className="atlas-paper-row__credit">
          {paper.formalized_by ? 'Formalized by' : 'Paper by'} <strong>{contributor}</strong>
        </p>
      )}
      <Models paper={paper} />
      <Link className="atlas-card__more" to={`/publications/${paper.slug}`} aria-label={`${action}: ${paper.title}`}>
        {action} →
      </Link>
    </article>
  );
}
