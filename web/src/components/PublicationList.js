/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useEffect, useMemo, useState } from 'react';
import Page from './Page';
import Band from './Band';
import Section from './Section';
import { ContributionRow, Tags } from './Paper';

export default function PublicationList({ papers }) {
  const [tag, setTag] = useState(null);
  const [query, setQuery] = useState('');

  // A tag link such as /publications?tag=Algebra preselects that tag.
  useEffect(() => {
    const t = new URLSearchParams(window.location.search).get('tag');
    if (t) setTag(t);
  }, []);

  const allTags = useMemo(() => [...new Set(papers.flatMap((p) => p.tags))].sort(), [papers]);
  const q = query.trim().toLowerCase();
  const byTopic = new Map();
  for (const paper of papers) {
    if (tag && !paper.tags.includes(tag)) continue;
    if (q && ![paper.title, paper.area, paper.authors, paper.summary, ...paper.tags].join(' ').toLowerCase().includes(q)) continue;
    const topic = paper.area || 'Other research';
    if (!byTopic.has(topic)) byTopic.set(topic, []);
    byTopic.get(topic).push(paper);
  }
  const topics = [...byTopic.keys()].sort((a, b) => a.localeCompare(b, 'en'));

  return (
    <Page
      bands
      title="Publications"
      description="New mathematics from people working with AI"
      eyebrow="Research"
      lead={<>
        New mathematics from people working with AI.{' '}
        <a href="https://research.meta.ai/blog/solving-open-research-problems-together">Read how this collaboration works</a>,
        part of a future where{' '}
        <a href="https://www.meta.com/thefutureisforeveryone">everyone can contribute to scientific progress</a>.
      </>}>
      <Band>
        <input
          className="atlas-paper-filter"
          type="search"
          aria-label="Search papers by title, author or topic"
          placeholder="Search by title, author or topic"
          value={query}
          onChange={(e) => setQuery(e.target.value)}
        />
        <Tags tags={allTags} active={tag} onPick={setTag} />
        {topics.map((topic) => (
          <Section key={topic} title={topic}>
            <div className="atlas-paper-list">
              {byTopic.get(topic).map((paper) => <ContributionRow key={paper.slug} paper={paper} />)}
            </div>
          </Section>
        ))}
        {topics.length === 0 && <p className="atlas-muted">No papers match.</p>}
      </Band>
    </Page>
  );
}
