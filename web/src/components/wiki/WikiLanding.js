/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Link from '@docusaurus/Link';
import Page from '../Page';
import Band from '../Band';
import Section from '../Section';
import Cards, { Card, Label } from '../Cards';
import SiteSearch from '../search/SiteSearch';
import { useWiki, wikiPath } from './wikiData';
import { Progress, number } from './Stage';
import useSections from '../../sections';
import styles from './Wiki.module.css';

function FieldCard({ field }) {
  const full = field.snapshot_pages > 0;
  return (
    <Card to={wikiPath(field.id)} title={field.title} text={field.summary}>
      <span className={styles.fieldFacts}>
        <span>{number(field.pages)} pages · {number(field.folders)} topics</span>
        {field.pr && <Progress proved={field.pr} long />}
      </span>
      <Label accent={full}>{full ? 'Every page' : 'Topics only'}</Label>
    </Card>
  );
}

export default function WikiLanding() {
  const wiki = useWiki();
  const design = useSections().link('contribute', '/contribute#design-the-experience');
  return (
    <Page
      bands
      title="Learn"
      description="The ATLAS graph as a wiki: every result with its statement, source and dependencies."
      eyebrow="Learn"
      heading="The ATLAS wiki"
      lead={<>
        Find your way into mathematics, from what you already know to what you want to understand. Each page explains a
        result and links to the results it builds on. This is a first version: if you’d like to make learning here clearer
        or more engaging, {design ? <Link to={design}>help design the experience</Link> : 'help design the experience'}.
      </>}
      header={wiki.ready && <SiteSearch preset="learn" />}>
      <Band>
        {!wiki.ready ? (
          <p>The wiki snapshot is missing. Run <code>scripts/refresh-wiki.py</code> to write it.</p>
        ) : (
          wiki.areas.map((area) => (
            <Section key={area.title} title={area.title}>
              <Cards>{area.fields.map((field) => <FieldCard key={field.id} field={field} />)}</Cards>
            </Section>
          ))
        )}
      </Band>
    </Page>
  );
}
