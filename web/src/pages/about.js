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
import Section from '@site/src/components/Section';

export default function About() {
  const { repo, sections } = useDocusaurusContext().siteConfig.customFields;
  return (
    <Page
      title="About"
      description="What ATLAS is, why Meta builds it, and how it is licensed"
      heading="About ATLAS"
      lead="ATLAS brings mathematics together, from its foundations to science and engineering, in one open, machine-checked library that people and AI can learn from and build on.">
      <Section id="origin" title="Why Meta builds ATLAS">
        <p>
          We want the AI era to expand what mathematicians can discover and put more of that mathematics to work in science
          and engineering. No single lab can do that alone. FAIR, Meta’s Fundamental AI Research team, started Atlas-Lean to
          build an open, machine-checked foundation with mathematicians and the Lean community. Atlas-Lean builds on{' '}
          <a href="https://leanprover-community.github.io/mathlib4_docs/">Mathlib</a> and complements projects like{' '}
          <a href="https://taucetiproject.org/">Tau Ceti</a>.
        </p>
        <p>
          We publish Atlas-Lean through <a href={repo}>Facebook Research on GitHub</a> so that others can build on it too.{' '}
          <a href="https://pytorch.org/blog/pytorchfoundation/">PyTorch</a> and{' '}
          <a href="https://react.dev/blog/2026/02/24/the-react-foundation">React</a> are examples of open-source tools that started
          at Meta and became useful far beyond it. Atlas-Lean is a separate project, with its own maintainers and review process.
        </p>
        <p>
          A shared library lets researchers build on what’s already known and spend more time on what isn’t, with Lean to
          check new proofs. Read about{' '}
          <a href="https://research.meta.ai/blog/solving-open-research-problems-together">researchers working with AI on open problems</a>
          {sections.research ? <>{' '}or browse the <Link to="/publications">Atlas-Lean publications</Link>.</> : '.'}
        </p>
      </Section>

      <Section id="licensing" title="Open source and licensing">
        <p>
          Atlas-Lean’s source, proofs, and review process are public. The current library is released under the{' '}
          <a href={`${repo}/blob/main/LICENSE`}>Apache License 2.0</a>. The version 1 archive is covered by a{' '}
          <a href={`${repo}/blob/618041f21d0137d0fcc8b16141a8d57d2d5ccfb1/v1/LICENSE`}>separate license</a>.
        </p>
        <p>
          The license file also includes a notice that the codebase is not intended for training, fine-tuning, distilling,
          evaluating, or otherwise developing machine-learning models.
        </p>
        <p>
          <strong>Using Atlas-Lean.</strong> You don’t need a Meta account or a Meta AI model to browse the library or check a
          proof. The library is built on Lean and Mathlib, and the source and contribution process are public.{' '}
          <Link to="/contribute">See how to contribute</Link>.
        </p>
      </Section>
    </Page>
  );
}
