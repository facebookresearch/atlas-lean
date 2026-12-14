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
import Section from '@site/src/components/Section';
import Buttons from '@site/src/components/Buttons';

// The graph's five stages, from the How it works section of the atlas-lean README.
const STAGES = [
  ['To break down:', 'too big for one node; split it into smaller ones.'],
  ['Waiting:', 'stated on its page; something it uses isn’t in Lean yet.'],
  ['Ready to state:', 'everything it uses is in Lean; write its statement.'],
  ['Ready to prove:', 'the statement and what it needs are done; write the proof.'],
  ['Proved:', 'Lean checks it.'],
];

// Example big goals.
const GOALS = [
  [
    'Scientific computing',
    'Prove error bounds for the simulations that science and engineering rely on. Sub-goals may include formalizing numerical analysis.',
  ],
  ['Quantum computer design', 'Build quantum-chip design and optimisation software with proved guarantees.'],
  [
    'Law',
    <>
      Find where French tax and benefit rules make earning one more euro leave you worse off. Sub-goals may include
      bringing <a href="https://github.com/MLanguage/mlang">Mlang</a>’s M code, the official French income-tax computation,
      into Lean.
    </>,
  ],
];

const PROPOSAL = [
  ['Why does it matter?', 'What it would change, and for whom.'],
  ['Why does formalization help?', 'How formal methods would speed this agenda up, or make possible what is out of reach today.'],
  ['What are the first milestones?', 'Stepping stones with a clear measure of success, each reachable within three months.'],
];

function Terms({ items }) {
  return <ul>{items.map(([term, text]) => <li key={term}><strong>{term}</strong> {text}</li>)}</ul>;
}

// The section titles follow the "Where people help" columns on the home page.
export default function Contribute() {
  const { repo, sections } = useDocusaurusContext().siteConfig.customFields;
  return (
    <Page
      bands
      title="Contribute"
      description="Set the direction, orchestrate the agents, or design the experience"
      eyebrow="Contribute"
      heading="Build the future of Maths, in the AI era"
      lead={<>
        AI agents work at scale. People choose where that work goes, check that it’s right, and make it useful.<br />
        Bring a problem worth solving, an explanation worth sharing, or a pair of fresh eyes.<br />
        Everyone is welcome, and contributors get credit for all their work.
      </>}>
      <Band
        id="set-the-direction"
        title="Set the direction"
        lead="Big goals are the north stars of ATLAS: ambitious problems in mathematics, science and engineering. People propose them, then work out the sub-goals each one needs; these choices shape the resource allocation.">
        <Section id="propose-target" title="What makes a good proposal?">
          <p>
            We look for ambitious north stars that formal methods are particularly well suited to tackling, and that break
            into stepping stones whose progress can be measured.
          </p>
          <Terms items={PROPOSAL} />
        </Section>
        <Section id="goal-examples" title="Examples">
          {GOALS.map(([area, goal]) => <p key={area}><strong>{area}.</strong> {goal}</p>)}
        </Section>
        <p>
          How goals are proposed, discussed and chosen is still being designed. For now, a proposal opens an issue on
          GitHub.
        </p>
        <Buttons
          links={[
            ['Propose a goal', `${repo}/issues/new?template=target.yml`],
            ...(sections.research ? [['See the open problems →', '/open-problems', 'open-problems']] : []),
          ]}
        />
      </Band>

      <Band
        id="orchestrate-the-agents"
        anchors={['do-it-yourself', 'pick-a-task']}
        title="Orchestrate the agents"
        lead={<>
          People design how the agents work: the <a href={`${repo}/tree/main/docs`}>workflows</a> they follow, the tools they
          use and the <a href={`${repo}/tree/main/.agents`}>skills</a> they load. We measure throughput, latency and quality,
          and improve the workflow where it falls short.
        </>}>
        <Section id="how-it-works" title="How it works">
          <p>
            ATLAS is organised as a graph. Each node is a result, such as a definition or a theorem, with a page that states
            it, credits its source and links the results it depends on. Its edges lead down to prerequisites and up to
            consequences. Open problems sit on the graph too, as targets for anyone to take. Every node is at one of five
            stages:
          </p>
          <Terms items={STAGES} />
          <p>
            Agents do most of the work: they break topics into smaller results, write the pages and the Lean statements, and
            prove them. Lean checks every proof, reviewers check each statement against its source, and every change goes
            through git, pull requests and continuous integration, as described in the{' '}
            <a href={`${repo}/blob/main/CONTRIBUTING.md`}>contributing guide</a>.
          </p>
        </Section>
      </Band>

      <Band
        id="design-the-experience"
        title="Design the experience"
        lead="We want anyone curious about mathematics to find their way in. A student, an engineer or a researcher from another field should be able to start from what they know and follow any result as far as they wish; likewise, mathematicians should be able to digest the landmark results that superintelligent agents prove in their own field.">
        <Section id="ways-to-help" title="Ways to help">
          <Terms
            items={[
              ['Explain:', 'add intuitions, examples and pictures to a result’s page.'],
              ['Build paths:', 'suggest routes through the graph, from a starting point to a result worth reaching.'],
              ['Make long proofs digestible:', 'turn long proofs, including those found by AI, into ideas and steps a mathematician can follow.'],
              ['Try new formats:', 'videos, stories or interactive pages that bring a result to life.'],
              [
                'Bring fresh eyes:',
                <>
                  <a href={`${repo}/labels/source-review`}>compare a result with its source</a>, or{' '}
                  <a href={`${repo}/issues/new?template=page-problem.yml`}>report a missing assumption or a citation error</a>. No
                  Lean needed.
                </>,
              ],
            ]}
          />
        </Section>
        {sections.research && (
          <Section id="formalized-papers" title="Share a new result as a write-up paper">
            <p>
              Have a new result? Write it up as a paper and share it; papers appear in Research, under{' '}
              <Link to="/publications">Publications</Link>. How papers are submitted is still being defined.
            </p>
          </Section>
        )}
        <p>To suggest a change to this site, open an <a href={`${repo}/issues`}>issue on GitHub</a> or use the Contact form in the footer.</p>
      </Band>
    </Page>
  );
}
