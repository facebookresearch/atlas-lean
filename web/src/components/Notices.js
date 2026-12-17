/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import ReactMarkdown from 'react-markdown';
import useBaseUrl from '@docusaurus/useBaseUrl';
import Page from './Page';

// The Notices page (plugins/notices): THIRD_PARTY_NOTICES.md, its title as the heading, and its links to files under
// static/ (the licence texts) pointing to their copies in the built site.
function NoticeLink({ href, children }) {
  const local = useBaseUrl(href.replace(/^static\//, '/'));
  return <a href={href.startsWith('static/') ? local : href}>{children}</a>;
}

export default function Notices({ notices }) {
  const [heading, ...body] = notices.text.split('\n');
  return (
    <Page title="Notices" description="The third-party works the ATLAS website includes, and their licences" heading={heading.replace(/^#\s*/, '')}>
      <ReactMarkdown components={{ a: NoticeLink }}>{body.join('\n')}</ReactMarkdown>
    </Page>
  );
}
