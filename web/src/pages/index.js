/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useEffect } from 'react';
import Layout from '@theme/Layout';
import Link from '@docusaurus/Link';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import useSections from '@site/src/sections';
import Band from '@site/src/components/Band';
import Buttons from '@site/src/components/Buttons';
import Columns from '@site/src/components/Columns';
import { isOldMapHash } from '@site/src/redirects';

// The ATLAS logo and two short lines on one picture; scrolling down explains the vision. A build whose home page is
// the `cover` alone (docusaurus.config.js) has the picture without the bands.
// The text below follows the Vision section of the atlas-lean README and the opening of its
// CONTRIBUTING.md (where people help): keep them in step.
const NAME = 'ATLAS';
const LINES = ['The Graph of all Maths', 'To accelerate Science and Engineering'];

const GOALS = [
  {
    title: 'Automated research',
    text: 'Provide the foundations for research that can be made quantitative and expressed in mathematics, with a particular focus on science and engineering. Many important problems, stated in simple, precise terms, so that checking a proposed solution comes down to compiling it in a formal language.',
  },
  {
    title: 'Organizing, exploring and learning mathematics',
    text: 'Make mathematics easy to find, understand, explore and learn, for people and agents alike, by organizing it and showing it clearly: as an interactive graph, a wiki, and reading routes and courses.',
  },
];

const PEOPLE = [
  {
    title: 'Set the direction',
    text: 'People decide which areas and results matter most. Their choices orient agents’ work.',
  },
  {
    title: 'Orchestrate the agents',
    text: 'People design how the agents work, and measure throughput, latency and quality to improve it.',
  },
  {
    title: 'Design the experience',
    text: 'People shape what people read, to suit their needs and taste. Clear pages reach a wider audience and ease the steering of where the agents go next.',
  },
];

const AGENTS = 'AI agents do most of the work. They break topics into smaller results, write and review contents, propose conjectures and prove new mathematics. On the formal side, Lean checks every proof, and reviewers check that each statement says what its source says.';

export default function Home() {
  const image = useBaseUrl('/img/home-hero.jpg');
  const mark = useBaseUrl('/img/atlas-mark-dark.svg');
  const explorer = useBaseUrl('/explorer');
  const story = useDocusaurusContext().siteConfig.customFields.home === 'story';
  const contribute = useSections().link('contribute', '/contribute');
  useEffect(() => {
    if (isOldMapHash(window.location.hash)) window.location.replace(`${explorer}${window.location.hash}`);
  }, [explorer]);

  return (
    <Layout title={NAME} description={LINES.join('. ')}>
      <main>
        <section className="atlas-cover" style={{ backgroundImage: `url(${image})` }}>
          <div className="atlas-container">
            <h1>
              <img src={mark} alt="" width="85" height="91" />
              {NAME}
            </h1>
            <p className="atlas-cover__lines">
              {LINES.map((line) => <span key={line}>{line} </span>)}
            </p>
            <Buttons links={[['Explore', '/explorer'], ...(contribute ? [['Contribute', contribute]] : [])]} />
          </div>
          {story && (
            <Link className="atlas-cover__more" to="/#vision" aria-label="Read our mission">
              <svg viewBox="0 0 12 20" aria-hidden="true"><path d="M6 .8v18.4M2 15.2l4 4 4-4" /></svg>
            </Link>
          )}
        </section>
        {story && (
          <>
            <Band id="vision" title="Our Mission"><Columns items={GOALS} /></Band>
            <Band title="Where people help"><Columns items={PEOPLE} /></Band>
            <Band title="Where AIs help" lead={AGENTS} />
          </>
        )}
      </main>
    </Layout>
  );
}
