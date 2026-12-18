/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';

// The sections of this build (docusaurus.config.js, SECTIONS) and where a link into one goes: its page in a build with
// the section, else the section's page elsewhere, else nowhere (null: show the words without a link, or leave the
// link out).
export default function useSections() {
  const { sections, elsewhere } = useDocusaurusContext().siteConfig.customFields;
  return { has: sections, link: (section, to) => (sections[section] ? to : elsewhere[section] || null) };
}
