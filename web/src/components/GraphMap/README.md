# The Graph page's map

The Graph page (`src/pages/explorer.js`, "The Graph of all Maths") draws one zoomable map of every
result from these files. They began as the project map of the public ATLAS site
(https://facebookresearch.github.io/atlas-lean/dependencies/map/index.html), AutoformBot's renderer
in atlas-lean. Since 2026-12-13 this site is the map's source of truth: the files are maintained
here, and nothing is copied back from atlas-lean.

| File | What it does |
| --- | --- |
| `index.js` | The React component: sizes the map to the window, routes its links, mounts it in the browser only |
| `mount.js` | Gives the map its data, KaTeX and the page's address |
| `data.js` | Reads the data files in `static/graph-map/<commit>/` and inflates the gzipped ones |
| `engine.js` | The map itself: camera, drawing, search, selection, history and the reading pane |
| `layout.js` | Packs parts and results into boxes, and routes the links between them |
| `localGraph.js` | A result's local graph: what it builds on, and what uses it |
| `texPlain.js` | A formula's TeX as plain text, for SVG labels and accessible names |
| `map.css` | The map's styles, in the site's palette, all under the map's `pm-` classes |
| `styles.module.css` | The page's frame around the map |
| `snapshot.json` | The data's pin, written by `scripts/refresh-graph-map.py` |

## Where it comes from

- Repository: https://github.com/facebookresearch/atlas-lean
- Path: `autoform/autoform_cli/ui/assets/` (and `LICENSE` from the repository root)
- Commit: `190c90124f62a136e168eee6df7cbfa84f2cb035` on `main` (2026-12-11 08:06 PST)

| File here | File at that commit | SHA-256 as copied |
| --- | --- | --- |
| `texPlain.js` | `tex-plain.js` | `46686c319f1f8577f68470331edff9c6f98a2be5c53465cd1369d9b0f8efad0e` |
| `layout.js` | `project-map-layout.js` | `77ed855a4866a3fc1319b198d192c4f38e27d3a320f9453ccb7393b8d114695e` |
| `localGraph.js` | `project-map-local.js` | `44fbeb1c150f0fa91b0ae7e5f1bbfd93b31fe22d93c40b3d86e60f9b378e6401` |
| `engine.js` | `project-map.js` | `f64f4759715cc9b181cab6b8af4174242c4188b3043b240c5028bae7a36acc37` |
| `map.css` | `project-map.css` | `75c9b51fe29faa7a3b1c382b6dfedea65c876290b609bc48952aae6cfc9728bb` |
| `LICENSE` | `LICENSE` | `fc78801eadec58b04e0d5cabe735eb6808e23f47b0cb92b89b55792019b54131` |

`LICENSE` is unchanged. Every other file in the table has been modified, and opens with a line
saying so.

## Changes made here

- 2026-12-13: the map's top bar has no Home link; the site's navbar leads home.
- 2026-12-13: the scripts are ES modules that `mount.js` imports, and the map draws into the element
  the page gives it and takes down its own listeners, observers and timers. Gone with this: the
  embedding in the public site's book pages, the reading pane's fetch of a result's page in the
  book, MathJax, and the public page's own styles. Colours come from the site's palette, and the
  legend and progress bars take theirs from the stylesheet.
- 2026-12-14: Display › Syllabus (off by default, `syllabus=on`) ports atlas-lean PR #38242 "Syllabus" by
  Deicyde, head 8fdd3fc11057248153affb3637f1248e52d2732d on b0456edc: `layout.js` gains
  `partDag` (DAG_IN 3, DAG_SHARE 0.25), `packLayered` (LAYERS_FROM 4, LAYERS_READ 0.9), `clearRoutes`,
  `routeZoom`, trunks in `routeThroughGaps` and the layered `focusCamera`; `engine.js` gains
  `drawPartRoutes` (at-rest routes, 1 to 3 px, 8 px heads; a picked part's arrows replace its routes and
  turn the others faint). Changed here: the fewest columns that hold the widest layer win among those
  that read as well (a chain takes the width); titles keep two lines (BAND2); Edges off does not hide
  the routes; the routes carry no flowing dots; the legend names them only with Syllabus on.
- 2026-12-18: `data.js` exports `ORIGINS`, `linkOrigins` and `resultOrigin`, which read where each
  link comes from in data rendered with `--dependencies-from-lean` ([The data](#the-data)).

## License

Apache License 2.0. `LICENSE` is atlas-lean's license file as it stands, with its notice line:
"Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML
models". atlas-lean's `NOTICE` keeps attribution notices for Lean modules and scripts of that
repository; none of them covers these files, so it is not copied here. It is at
https://github.com/facebookresearch/atlas-lean/blob/190c90124f62a136e168eee6df7cbfa84f2cb035/NOTICE.

## The data

`scripts/refresh-graph-map.py` copies the published map's data (`autoform-project-map/v1`) into
`static/graph-map/<commit>/`: `index.json` (the regions), `parts/<shard>.json.gz` (a part's children
and results), `search.json.gz` (titles and Lean names, read on the first search) and
`relations.json.gz` (every result's uses, read when a local graph first opens). `data.js` reads
them, and points each result's page link to the wiki (`/wiki/<id>`) when `static/wiki/index.json`
lists it, else to the page on GitHub at the data's commit.

A link between parts (`region_edges`, a part's `edges`) is `[user, used, statement, proof]`, which
count the pairs of results it joins: each pair once, as a statement link when the user's statement
uses the other result and as a proof link otherwise. Data rendered with `--dependencies-from-lean`
also says where links come from. `index.json` then lists the origins, `["planned", "compiled",
"bridge", "mathlib"]`, as its `origins`. A link between parts follows its totals with a statement
and a proof count for each origin after planned, less the trailing pairs that are zero, and planned
is what they leave of the totals. A link between results (`result_edges`, `boundary_edges`) has its
origin's place in the list as a fifth value unless it is planned. In data without `origins`, every
link is planned. `data.js` exports `ORIGINS`, `linkOrigins` and `resultOrigin`, which read them,
and `scripts/refresh-graph-map.py` refuses data whose origins they could not read.

The map keeps its place in the address (`#result=<id>`, `#part=<id>`; under a hash router
`#/explorer?result=<id>`), so wiki pages and search results can link to a place on it.

## Changing the map

Edit the files here, and add a line to "Changes made here". When the data's format changes,
refresh it with `scripts/refresh-graph-map.py` and adapt `engine.js`. Build the site (both builds, and
under the hash router) and check the Graph page.
