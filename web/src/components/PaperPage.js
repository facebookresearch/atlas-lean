/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Link from '@docusaurus/Link';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import Page from './Page';
import Note from './Note';
import { Label } from './Cards';
import { Models, Status, Tags } from './Paper';

const STATUS_LABEL = { proved: 'Fully proved', conditional: 'Proved under named assumptions', partial: 'Partial' };

function citation(p, repo) {
  const authors = p.authors || '';
  return `@misc{atlas-${p.slug},\n  title  = {${p.title}},\n  author = {${authors}},\n  note   = {Lean formalization in Atlas-Lean${p.versions ? `, ${p.versions}` : ''}},\n  url    = {${repo}}\n}`;
}

export default function PaperPage({ paper: p }) {
  const { repo } = useDocusaurusContext().siteConfig.customFields;
  const lean = p.links?.lean || '';

  return (
    <Page
      title={p.title}
      description={p.summary}
      eyebrow={<><Link to="/publications">Publications</Link> · {p.area}</>}
      lead={<>{p.authors}{p.reviewers ? ` · Reviewed by ${p.reviewers}` : ''}</>}
      header={<><Models paper={p} full /><Tags tags={p.tags} /></>}>
      <div className="atlas-paper">
        <div>
          <h2>Summary</h2>
          <p>{p.summary}</p>

          <h2>Main results</h2>
          {p.results.length > 0 ? (
            <table>
              <thead><tr><th>Result</th><th>Lean declaration</th><th>Status</th></tr></thead>
              <tbody>
                {p.results.map((r) => (
                  <tr key={r.declaration}>
                    <td>{r.title}</td>
                    <td>{lean && r.file ? <a href={`${lean}/${r.file}`}><code>{r.declaration}</code></a> : <code>{r.declaration}</code>}</td>
                    <td>{STATUS_LABEL[r.status] || r.status}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          ) : (
            <Note>The Lean for this paper is on its way. This table will then list each main result, the declaration that proves it, and whether the proof is complete, conditional or partial.</Note>
          )}

          <h2>Who did what</h2>
          <ul>
            <li><b>Paper:</b> {p.authors}{p.models?.paper ? `, with ${p.models.paper}` : ''}.</li>
            {p.reviewers && <li><b>Review:</b> {p.reviewers}.</li>}
            {p.formalized_by && <li><b>Lean:</b> {p.formalized_by}{p.models?.formalization ? `, with ${p.models.formalization}` : ''}.</li>}
          </ul>
        </div>

        <aside className="atlas-card atlas-paper__side">
          <Status paper={p} />
          {p.links?.pdf ? <a className="button button--primary" href={p.links.pdf}>Read the paper (PDF)</a> : <span className="button button--secondary disabled">PDF soon</span>}
          {p.links?.interactive && <a className="button button--secondary" href="#read">Read with the Lean side by side</a>}
          {lean && <a className="button button--secondary" href={lean}>Browse the Lean</a>}
          <Label as="h4">Versions</Label>
          <div>{p.versions || 'Pinned at release'}{p.published ? <><br />Formalization published {p.published}</> : null}</div>
          <Label as="h4">Cite</Label>
          <pre>{citation(p, repo)}</pre>
          <Label as="h4">In the Explorer</Label>
          <Link to="/explorer">Browse the Atlas graph →</Link>
        </aside>
      </div>

      {p.links?.interactive && (
        <section className="atlas-reader" id="read">
          <div className="atlas-reader__head">
            <h2>Read it with the Lean</h2>
            <a href={p.links.interactive}>Open full screen ↗</a>
          </div>
          <p className="atlas-muted">The interactive paper shows each statement beside the Lean that proves it.</p>
          <iframe
            className="atlas-reader__frame"
            src={p.links.interactive}
            title={`${p.title}, interactive version`}
            loading="lazy"
            sandbox="allow-scripts allow-popups allow-popups-to-escape-sandbox"
          />
        </section>
      )}
    </Page>
  );
}
