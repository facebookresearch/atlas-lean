/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { createContext, useContext } from 'react';
import ReactMarkdown from 'react-markdown';
import remarkMath from 'remark-math';
import rehypeKatex from 'rehype-katex';
import Link from '@docusaurus/Link';
import remarkPipeTables from './pipeTables';
import { wikiPath } from './wikiData';
import { Progress, StageDot } from './Stage';
import 'katex/dist/katex.min.css';
import styles from './Wiki.module.css';

const KATEX = [rehypeKatex, { trust: false, strict: 'ignore', throwOnError: false }];

// The markdown file being shown (a path under the roadmap folder), the wiki helpers, and what is
// known about the nodes it links to: { stage } for a page, { proved } for a folder.
export const MarkdownContext = createContext({ source: 'README.md', wiki: null, about: () => null });

export function WikiLink({ href, children }) {
  const { source, wiki, about } = useContext(MarkdownContext);
  const target = wiki?.resolve(href, source);
  if (!target) return <span>{children}</span>;
  if (target.url) {
    return (
      <Link href={target.url} className={target.outside ? styles.outsideLink : undefined}
        title={target.outside ? 'Not in this snapshot: opens on GitHub' : undefined}>
        {children}
      </Link>
    );
  }
  const known = about(target.id);
  return (
    <>
      <Link to={wikiPath(target.id)}>{children}</Link>
      {known?.stage && <StageDot code={known.stage} />}
      {known?.proved && <Progress proved={known.proved} />}
    </>
  );
}

function WikiImage({ src, alt }) {
  const { source, wiki } = useContext(MarkdownContext);
  const target = wiki?.resolve(src, source);
  const label = alt ? `Image: ${alt}` : 'Image';
  return target?.url ? <Link href={target.url}>{label}</Link> : <span>{label}</span>;
}

const COMPONENTS = { a: WikiLink, img: WikiImage };

export default function WikiMarkdown({ children, className }) {
  return (
    <div className={className}>
      <ReactMarkdown skipHtml remarkPlugins={[remarkMath, remarkPipeTables]} rehypePlugins={[KATEX]} components={COMPONENTS}>
        {children}
      </ReactMarkdown>
    </div>
  );
}

// A title or other one-line text: maths and code, no paragraphs or links.
export function InlineMarkdown({ children }) {
  return (
    <ReactMarkdown skipHtml unwrapDisallowed disallowedElements={['p', 'a', 'img', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6']}
      remarkPlugins={[remarkMath]} rehypePlugins={[KATEX]}>
      {children || ''}
    </ReactMarkdown>
  );
}

// Text for the browser tab: the title without maths delimiters or markdown.
export function plainTitle(text) {
  return (text || '').replace(/\$+([^$]*)\$+/g, '$1').replace(/[`*_]/g, '').trim();
}
