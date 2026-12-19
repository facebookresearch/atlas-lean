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
import Page from '@site/src/components/Page';
import Band from '@site/src/components/Band';
import Cards, { Card } from '@site/src/components/Cards';
import Note from '@site/src/components/Note';
import SiteSearch from '@site/src/components/search/SiteSearch';
import 'katex/dist/katex.min.css';
import { researchProblems, researchProblemUrl } from '../examples/researchProblems';

export default function OpenProblems() {
  const { explorer, repo } = useDocusaurusContext().siteConfig.customFields;
  return (
    <Page
      bands
      title="Open problems"
      description="The big goals that give ATLAS its direction, and the open problems they break into"
      eyebrow="Research"
      lead={<>
        Big goals give ATLAS its direction. This page collects them: the north stars we’re pursuing, the sub-goals they
        break into, and, at the finest level, the precise statements still waiting for a proof in Lean
        (<a href={`${repo}/tree/main/library/WantedExt`}>WantedExt</a>).
      </>}
      header={<Note>Under construction: <Link to="/contribute#set-the-direction">contributions welcome</Link>.</Note>}>
      <Band>
        <Cards>
          {researchProblems.map(({ slug, title, question }) => (
            <Card key={slug} label="Open research problem" accent title={title} text={question}>
              <a className="atlas-card__more" href={researchProblemUrl(explorer, slug)}>Read the problem →</a>
            </Card>
          ))}
        </Cards>
      </Band>
      <Band
        id="collections"
        title="From open-problem collections"
        lead="Problems from published collections of open problems, such as the Erdős problems, the Kourovka Notebook and the Scottish Book, stated in Lean and placed on the graph. Search them, or keep to one area.">
        <SiteSearch preset="goals" />
        <Note>
          More open problems, and established results still waiting for a Lean proof, are kept as target statements in{' '}
          <a href={`${repo}/tree/main/library/WantedExt`}>WantedExt</a>.{' '}
          <Link to="/contribute#propose-target">Add an open problem →</Link>
        </Note>
      </Band>
    </Page>
  );
}
