/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React, { createContext, useContext, useEffect, useMemo, useState } from 'react';
import Link from '@docusaurus/Link';
import { Redirect } from '@docusaurus/router';
import useBaseUrl, { useBaseUrlUtils } from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import { PageMetadata } from '../PageTitle';
import { join, nameOf, parentOf, resolveNode, stageOf, useWiki, wikiPath } from './wikiData';
import WikiMarkdown, { InlineMarkdown, MarkdownContext, plainTitle } from './WikiMarkdown';
import { Progress, StageChip, StageDot, number } from './Stage';
import Buttons from '../Buttons';
import Note from '../Note';
import { useSearchSite } from '../search/site';
import { engineFor } from '../../search/engine.mjs';
import { loadMoved, movedTo } from '../GraphMap/moved';
import graphSnapshot from '@atlas/map-pin';
import styles from './Wiki.module.css';

const humanize = (name) => {
  const words = name.replace(/[-_]+/g, ' ').trim();
  return words.charAt(0).toUpperCase() + words.slice(1);
};

const KIND = { theorem: 'Theorem', definition: 'Definition', lemma: 'Lemma', example: 'Example', axiom: 'Axiom', structure: 'Structure' };

// A node the snapshot does not have may still be in the graph, as the search index knows it, or have moved (the map
// data's moved lists).
async function resolveAnywhere(id, wiki, search, mapData) {
  const result = await resolveNode(id, wiki);
  if (result.status !== 'missing') return result;
  const record = await engineFor(search).node(id).catch(() => null);
  if (record) return { ...result, status: 'graph', record };
  const to = movedTo(await loadMoved(new URL(mapData, window.location.href).href), id);
  return to && to !== id ? { ...result, status: 'moved', to } : result;
}

function useNode(id, wiki, search) {
  const [state, setState] = useState({ id, status: 'loading' });
  const mapData = useBaseUrl(`/${graphSnapshot.data}`);
  useEffect(() => {
    let live = true;
    resolveAnywhere(id, wiki, search, mapData)
      .then((result) => live && setState({ ...result, id }))
      .catch(() => live && setState({ id, status: 'error' }));
    return () => {
      live = false;
    };
  }, [id, wiki, search, mapData]);
  return state.id === id ? state : { id, status: 'loading' };
}

export const PAGE = `atlas-container atlas-body ${styles.page}`;

// Inside another page (the Graph page's Learn panel), a node renders as part of that page: no <main>, no page title
// or metadata of its own, an <h2> for its title, and none of the source links that page shows elsewhere.
export const Embedded = createContext(false);

function Shell({ children }) {
  if (useContext(Embedded)) return <article className={styles.embedded}>{children}</article>;
  return (
    <main>
      <article className={PAGE}>{children}</article>
    </main>
  );
}

function Metadata(props) {
  return useContext(Embedded) ? null : <PageMetadata {...props} />;
}

function Breadcrumbs({ wiki, id, trail, current }) {
  const area = wiki.fields.get(id.split('/')[0])?.area;
  // Inside another page the trail starts at the area, which has no page of its own there.
  const embedded = useContext(Embedded);
  return (
    <nav aria-label="Breadcrumbs" className={styles.crumbs}>
      <ol>
        {embedded ? area && <li>{area}</li> : <li><Link to={wikiPath('')}>{area || 'Learn'}</Link></li>}
        {trail.map(([cid, title]) => (
          <li key={cid}><Link to={wikiPath(cid)}><InlineMarkdown>{title}</InlineMarkdown></Link></li>
        ))}
        <li aria-current="page"><InlineMarkdown>{current}</InlineMarkdown></li>
      </ol>
    </nav>
  );
}

function Header({ kicker, title, children }) {
  const Title = useContext(Embedded) ? 'h2' : 'h1';
  return (
    <header className={styles.head}>
      {kicker && <p className="atlas-eyebrow">{kicker}</p>}
      <Title className={styles.title}><InlineMarkdown>{title}</InlineMarkdown></Title>
      {children}
    </header>
  );
}

function SourceLinks({ wiki, links }) {
  if (useContext(Embedded)) return null;
  return (
    <p className={styles.source}>
      {links.map(([label, url]) => <Link key={label} href={url}>{label}</Link>)}
      <span>Snapshot <code>{wiki.commit.slice(0, 12)}</code></span>
    </p>
  );
}

function FolderView({ wiki, folder }) {
  const { id } = folder;
  const extra = useMemo(() => new Map([...folder.folders, ...folder.pages].map((row) => [row[0], row[2]])), [folder]);
  const about = (target) => {
    if (parentOf(target) !== id || !extra.has(nameOf(target))) return null;
    const value = extra.get(nameOf(target));
    return Array.isArray(value) ? { proved: value } : { stage: value };
  };
  const unlisted = [...folder.folders.map((r) => [r, true]), ...folder.pages.map((r) => [r, false])].filter(([r]) => r[1]);
  const depth = id.split('/').length;
  const elsewhere = folder.pages.some((r) => !wiki.scope.page(join(id, r[0])))
    || folder.folders.some((r) => !wiki.scope.folder(join(id, r[0])));
  const field = wiki.fields.get(id);
  return (
    <Shell>
      <Metadata title={plainTitle(folder.title)} description={field?.summary} />
      <Breadcrumbs wiki={wiki} id={id} trail={folder.crumbs} current={folder.title} />
      <Header kicker={depth === 1 ? 'Field' : 'Topic'} title={folder.title}>
        <p className={styles.facts}>
          {folder.folders.length > 0 && <span>{number(folder.folders.length)} {folder.folders.length === 1 ? 'topic' : 'topics'}</span>}
          {folder.pages.length > 0 && <span>{number(folder.pages.length)} {folder.pages.length === 1 ? 'page' : 'pages'}</span>}
          {folder.pr && <Progress proved={folder.pr} long />}
        </p>
      </Header>
      {elsewhere && (
        <Note>What lies under this topic is not in this snapshot yet: its links open on GitHub.</Note>
      )}
      <MarkdownContext.Provider value={{ source: join(id, 'README.md'), wiki, about }}>
        <WikiMarkdown className={styles.body}>{folder.md}</WikiMarkdown>
        {unlisted.length > 0 && (
          <section className={styles.section}>
            <h2>Also in this folder</h2>
            <ul className={styles.entries}>
              {unlisted.map(([row, isFolder]) => (
                <li key={row[0]}>
                  <EntryLink wiki={wiki} id={join(id, row[0])} folder={isFolder} title={row[1]} />
                  {!isFolder && <StageDot code={row[2]} />}
                  {isFolder && <Progress proved={row[2]} />}
                </li>
              ))}
            </ul>
          </section>
        )}
      </MarkdownContext.Provider>
      <SourceLinks wiki={wiki} links={[['README on GitHub', wiki.sourceUrl(id, true)], ['Folder on GitHub', wiki.folderUrl(id)]]} />
    </Shell>
  );
}

function EntryLink({ wiki, id, folder, title }) {
  const inside = folder ? wiki.scope.folder(id) : wiki.scope.page(id);
  const text = <InlineMarkdown>{title}</InlineMarkdown>;
  if (inside) return <Link to={wikiPath(id)}>{text}</Link>;
  const url = folder ? wiki.folderUrl(id) : wiki.sourceUrl(id, false);
  return <Link href={url} className={styles.outsideLink} title="Not in this snapshot: opens on GitHub">{text}</Link>;
}

// Dependencies grouped by folder, the page's own folder first.
function byFolder(deps, first) {
  const groups = new Map();
  for (const dep of deps) {
    const where = parentOf(dep.id);
    if (!groups.has(where)) groups.set(where, []);
    groups.get(where).push(dep);
  }
  return [...groups].sort(([a], [b]) => (a === first ? -1 : b === first ? 1 : a.localeCompare(b)));
}

const DEP_GROUPS = [['ds', 'Its statement uses'], ['dp', 'Its proof uses'], ['dd', 'It depends on']];

function Dependencies({ wiki, page, refs, folder, shard }) {
  const groups = DEP_GROUPS.filter(([key]) => page[key]?.length);
  if (!groups.length) return null;
  const item = (i) => {
    const ref = refs[i];
    if (ref.length === 1) {
      const sibling = shard.pages[ref[0]];
      return { id: join(folder, ref[0]), title: sibling?.t, stage: sibling?.s };
    }
    return { id: ref[0], title: ref[1], stage: ref[2] };
  };
  const total = new Set(groups.flatMap(([key]) => page[key])).size;
  return (
    <section className={styles.section}>
      <h2>Depends on <span className={styles.count}>{number(total)}</span></h2>
      {groups.map(([key, label]) => (
        <div key={key}>
          {groups.length > 1 && <h3 className={`atlas-label ${styles.groupTitle}`}>{label}</h3>}
          {byFolder(page[key].map(item), folder).map(([where, deps]) => (
            <div key={where} className={styles.depGroup}>
              {where !== folder && <p className={styles.depPath}>{where}</p>}
              <ul className={styles.entries}>
                {deps.map((dep) => (
                  <li key={dep.id}>
                    <EntryLink wiki={wiki} id={dep.id} title={dep.title || humanize(nameOf(dep.id))} />
                    <StageDot code={dep.stage} />
                  </li>
                ))}
              </ul>
            </div>
          ))}
        </div>
      ))}
    </section>
  );
}

function PageView({ wiki, id, page, shard, parent }) {
  const folder = parentOf(id);
  const refStage = useMemo(() => new Map(shard.refs.filter((r) => r.length > 1).map((r) => [r[0], r[2]])), [shard]);
  const about = (target) => {
    if (parentOf(target) === folder && shard.pages[nameOf(target)]) return { stage: shard.pages[nameOf(target)].s };
    return refStage.get(target) ? { stage: refStage.get(target) } : null;
  };
  const stage = stageOf(page.s);
  return (
    <Shell>
      <Metadata title={plainTitle(page.t)} />
      <Breadcrumbs wiki={wiki} id={id} trail={[...parent.crumbs, [parent.id, parent.title]]} current={page.t} />
      <Header kicker={KIND[page.k] || (page.k ? humanize(page.k) : 'Page')} title={page.t}>
        {(stage || page.l) && (
          <dl className={styles.meta}>
            {stage && <div><dt className="atlas-label">Stage</dt><dd><StageChip code={page.s} /></dd></div>}
            {page.l && <div><dt className="atlas-label">Lean</dt><dd><code className={styles.lean}>{page.l}</code></dd></div>}
          </dl>
        )}
      </Header>
      <MarkdownContext.Provider value={{ source: `${id}.md`, wiki, about }}>
        <WikiMarkdown className={styles.body}>{page.md}</WikiMarkdown>
      </MarkdownContext.Provider>
      <Dependencies wiki={wiki} page={page} refs={shard.refs} folder={folder} shard={shard} />
      <SourceLinks wiki={wiki} links={[['Page on GitHub', wiki.sourceUrl(id, false)]]} />
    </Shell>
  );
}

// A node of the graph that is not in the snapshot: in the snapshot's own listing of its folder
// (`outside`, read on GitHub at the snapshot's commit) or only in the search index (`graph`, at
// the map's commit). Any other address is not found.
function Elsewhere({ wiki, site, id, state }) {
  const { parent, status, record } = state;
  const embedded = useContext(Embedded);
  let links;
  let title;
  if (status === 'outside' || status === 'graph') {
    const topic = status === 'graph' ? record.kind === 'topic' : Boolean(state.folder);
    title = record?.title || state.entry?.[1] || humanize(nameOf(id));
    const github = status === 'graph' ? site.github(id, topic) : topic ? wiki.folderUrl(id) : wiki.sourceUrl(id, false);
    links = [['Read it on GitHub', github], ...(embedded ? [] : [['See it on the map', site.map(id, topic)]])];
  } else {
    let near = parentOf(id);
    while (near && !(wiki.scope.folder(near) && wiki.fields.has(near.split('/')[0]))) near = parentOf(near);
    title = 'Page not found';
    links = [['Look on GitHub', wiki.folderUrl(parentOf(id))], [near ? 'Go to the nearest topic' : 'Go to the wiki home', wikiPath(near)]];
  }
  const message = {
    outside: 'This page is not in the wiki snapshot yet.',
    graph: 'This page is not in the wiki snapshot yet.',
    missing: 'There is no page at this address in the wiki snapshot.',
  }[status] || 'The wiki could not load this page. Check your connection and reload.';
  return (
    <Shell>
      <Metadata title={plainTitle(title)} />
      {parent && <Breadcrumbs wiki={wiki} id={id} trail={[...parent.crumbs, [parent.id, parent.title]]} current={title} />}
      <Header title={title} />
      <Note>{message}</Note>
      <Buttons links={links} />
    </Shell>
  );
}

// A page the roadmap moved: its new address (under the site's base, as a link would have it, except under the hash
// router), or inside another page, the page itself.
function Moved({ to }) {
  const embedded = useContext(Embedded);
  const { withBaseUrl } = useBaseUrlUtils();
  const hashRouter = useDocusaurusContext().siteConfig.future?.experimental_router === 'hash';
  if (embedded) return <WikiNode id={to} />;
  return <Redirect to={hashRouter ? wikiPath(to) : withBaseUrl(wikiPath(to))} />;
}

export default function WikiNode({ id }) {
  const wiki = useWiki();
  const site = useSearchSite(null, null);
  const state = useNode(id, wiki, site.base);
  if (state.status === 'loading') {
    return (
      <Shell>
        <Metadata title="Learn" />
        <p className={styles.loading} role="status">Loading…</p>
      </Shell>
    );
  }
  if (state.status === 'folder') return <FolderView wiki={wiki} folder={state.folder} />;
  if (state.status === 'page') return <PageView wiki={wiki} id={id} page={state.page} shard={state.shard} parent={state.parent} />;
  if (state.status === 'moved') return <Moved to={state.to} />;
  return <Elsewhere wiki={wiki} site={site} id={id} state={state} />;
}
