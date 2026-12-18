/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { useEffect } from 'react';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import pin from '@atlas/map-pin';
import Page from '@site/src/components/Page';
import { loadMoved, movedTo } from '@site/src/components/GraphMap/moved';
import { oldSiteTarget } from '@site/src/redirects';

export default function NotFound() {
  const base = useBaseUrl('/');
  const mapData = useBaseUrl(`/${pin.data}`);
  const { repo, sections } = useDocusaurusContext().siteConfig.customFields;
  // An address of the old public site goes to where its content is now; a roadmap page the roadmap has since moved
  // goes to its new id.
  useEffect(() => {
    const { pathname, hash, origin } = window.location;
    if (!pathname.startsWith(base)) return;
    const target = oldSiteTarget(pathname.slice(base.length), hash, repo, sections);
    if (!target) return;
    if (target.href) window.location.replace(target.href);
    else if (target.to) window.location.replace(`${base}${target.to.slice(1)}`);
    else {
      loadMoved(new URL(mapData, origin).href).then((moved) => {
        window.location.replace(`${base}wiki/${movedTo(moved, target.page) || target.page}${target.hash}`);
      });
    }
  }, [base, mapData, repo, sections]);
  return (
    <Page
      title="Page not found"
      lead={<>
        We could not find what you were looking for.<br />
        Please contact the owner of the site that linked you to the original URL and let them know their link is broken.
      </>}
    />
  );
}
