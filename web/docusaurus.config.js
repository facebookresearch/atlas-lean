/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// @ts-check
// One source, two builds (README.md): ATLAS_BUILD=public or internal, DEFAULT_BUILD otherwise (public in the exported
// tree). ATLAS_SECTIONS_OFF lists the sections a build leaves out (by default `research` in the public build): their
// pages, navbar entries, links and search tabs.
const DEFAULT_BUILD = 'public';
const BUILD = process.env.ATLAS_BUILD || DEFAULT_BUILD;
const SECTIONS_OFF = (process.env.ATLAS_SECTIONS_OFF ?? (BUILD === 'public' ? 'research' : '')).split(',').filter(Boolean);
const sections = { research: !SECTIONS_OFF.includes('research') };

// The map data's pin (plugins/map-pin). The internal build keeps its own copy of the data, under static/graph-map/;
// the public build reads the data atlas-lean's site publishes at dependencies/map/data/, with the pin and the files
// derived from it in static/dependencies/map/ (README.md, Data).
const MAP_PIN = BUILD === 'public' ? 'static/dependencies/map/pin.json' : 'src/components/GraphMap/snapshot.json';

// The public graph site, built by atlas-lean from graph/. The Explorer page runs
// that site's project map on a copy of its data and links here; set this if the
// public site moves.
const EXPLORER = new URL(process.env.ATLAS_EXPLORER_URL || 'https://facebookresearch.github.io/atlas-lean/');
if (!EXPLORER.pathname.endsWith('/')) EXPLORER.pathname += '/';
const REPO = 'https://github.com/facebookresearch/atlas-lean';

// A navbar panel entry: its title and a one-line description (hidden in the phone menu).
function navPage(target, title, description) {
  const link = /^https?:/.test(target) ? { href: target } : { to: target };
  return {
    ...link,
    html: `<span class="atlas-nav__title">${title}</span><span class="atlas-nav__desc">${description}</span>`,
  };
}

/** @type {import('@docusaurus/types').Config} */
const config = {
  title: 'ATLAS',
  tagline: 'Mathematics, checked by machine.',
  url: 'https://facebookresearch.github.io',
  baseUrl: '/atlas-lean/',
  organizationName: 'facebookresearch',
  projectName: 'atlas-lean',
  favicon: 'img/atlas-mark-favicon.svg',
  onBrokenLinks: 'throw',
  onBrokenMarkdownLinks: 'warn',
  trailingSlash: false,
  i18n: { defaultLocale: 'en', locales: ['en'] },

  customFields: {
    explorer: EXPLORER.href,
    repo: REPO,
    build: BUILD,
    sections,
  },

  // Redirect pages for the old public site's entry points (src/redirects.js maps the rest from the 404 page).
  staticDirectories: BUILD === 'public' ? ['static', 'static-public'] : ['static'],

  presets: [
    [
      'classic',
      /** @type {import('@docusaurus/preset-classic').Options} */
      ({
        docs: false,
        blog: false,
        pages: {
          exclude: [
            '**/_*.{js,jsx,ts,tsx,md,mdx}',
            '**/_*/**',
            '**/*.test.{js,jsx,ts,tsx}',
            '**/__tests__/**',
            ...(sections.research ? [] : ['open-problems.js']),
          ],
        },
        theme: { customCss: require.resolve('./src/css/custom.css') },
      }),
    ],
  ],

  plugins: [
    [require.resolve('./plugins/publications'), { path: '../publications', enabled: sections.research }],
    require.resolve('./plugins/wiki'),
    require.resolve('./plugins/fonts'),
    require.resolve('./plugins/notices'),
    [require.resolve('./plugins/map-pin'), { pin: require('path').resolve(__dirname, MAP_PIN) }],
    // The data only a section reads stays out of a build without it.
    [require.resolve('./plugins/omit'), { paths: sections.research ? [] : ['search/goals.json.gz', 'search-preview'] }],
  ],

  themeConfig:
    /** @type {import('@docusaurus/preset-classic').ThemeConfig} */
    ({
      colorMode: { defaultMode: 'light', respectPrefersColorScheme: true },
      ...(BUILD === 'internal' && {
        announcementBar: {
          id: 'prototype',
          content: 'Prototype on a local branch. Some content is sample data.',
          isCloseable: false,
        },
      }),
      navbar: {
        logo: {
          alt: 'ATLAS home',
          src: 'img/atlas-mark.svg',
          srcDark: 'img/atlas-mark-dark.svg',
          width: 24,
          height: 26,
        },
        // Explore and Research open a panel of their pages, each with a one-line description
        // (src/css/custom.css, "Navbar panels"); on phones the menu lists them under the section.
        // Learn and Contribute are links.
        items: [
          { to: '/wiki', label: 'Learn', position: 'left', activeBaseRegex: '/(wiki|search)(/|$)' },
          {
            type: 'dropdown',
            label: 'Explore',
            to: '/explorer',
            activeBaseRegex: '/(explorer|build)(/|$)',
            position: 'left',
            items: [
              navPage('/explorer', 'The Graph of all Maths', 'All of maths, connected.'),
              navPage('/build', 'Use ATLAS', 'See what’s in Lean, and build on it.'),
            ],
          },
          ...(sections.research
            ? [
                {
                  type: 'dropdown',
                  label: 'Research',
                  to: '/open-problems',
                  activeBaseRegex: '/(open-problems|publications)(/|$)',
                  position: 'left',
                  items: [
                    navPage('/open-problems', 'Open problems', 'The goals we’re pursuing.'),
                    navPage('/publications', 'Publications', 'New results, written up as papers.'),
                  ],
                },
              ]
            : []),
          { to: '/contribute', label: 'Contribute', position: 'left' },
          { href: REPO, label: 'GitHub', position: 'right' },
        ],
      },
      footer: {
        style: 'dark',
        links: [
          {
            title: 'ATLAS',
            items: [
              { label: 'About', to: '/about' },
              // The AI4Math research pods interest form (Google Form, public).
              { label: 'Contact', href: 'https://docs.google.com/forms/d/e/1FAIpQLSfbLEjieJ5ulfzKAVHYhKo_iMm80G9Eq7iQowiFd0Nq3-Xcww/viewform' },
              { label: 'Search', to: '/search' },
            ],
          },
          {
            title: 'Contribute',
            items: [
              { label: 'Contributing guide', href: `${REPO}/blob/main/CONTRIBUTING.md` },
              { label: 'GitHub', href: REPO },
            ],
          },
          {
            title: 'Legal',
            // Please do not remove the privacy and terms links: they are a legal requirement.
            items: [
              { label: 'Privacy', href: 'https://opensource.fb.com/legal/privacy/' },
              { label: 'Terms', href: 'https://opensource.fb.com/legal/terms/' },
              ...(BUILD === 'public' ? [{ label: 'Notices', to: '/notices' }] : []),
            ],
          },
        ],
        copyright: `Copyright © ${new Date().getFullYear()} Meta Platforms, Inc.`,
      },
    }),
};

module.exports = config;
