# The ATLAS website

The website of [ATLAS](https://github.com/facebookresearch/atlas-lean): the home page, the wiki (Learn), the Graph of
all Maths, the search and Use ATLAS, Contribute, and, when the Research section is on, the open problems and the
publications. It is a [Docusaurus](https://docusaurus.io/) 2 site.

## Build

    npm ci
    npm run build          # writes build/
    npm run start          # a local server with live reload

The build needs the site's data in `static/` (below). Node 18 or later; atlas-lean's workflow builds with Node 20:
`ATLAS_BUILD=public npm --prefix web ci && npm --prefix web run build`, into `web/build/`. The public build is served
at `https://facebookresearch.github.io/atlas-lean/` (`baseUrl` `/atlas-lean/`, `trailingSlash: false`, no hash
router).

## Two builds, one source

The site is maintained in one place and built two ways. `ATLAS_BUILD` picks the build:

- `public`, the default of this tree: GitHub Pages at https://facebookresearch.github.io/atlas-lean/, with redirects for
  the old site's addresses (`plugins/redirects`, `src/redirects.js`). Its navbar has two tabs, Wiki and Graph; it has
  no footer; its home page is the picture alone (the logo, the name and the motto), with Explore and Contribute buttons.
- `internal`: a preview build kept by the maintainers.

`ATLAS_SECTIONS_OFF` lists the sections a build leaves out (`SECTIONS` in `docusaurus.config.js`): `research`
(`/open-problems`, `/publications` and the paper pages), `contribute` (`/contribute`), `about` (`/about`) and `build`
(`/build`, Use ATLAS). The public build leaves them all out by default: `ATLAS_SECTIONS_OFF= npm run build` builds every
section, `ATLAS_SECTIONS_OFF=research` all but Research. A section left out has no pages, navbar entries or search tabs;
a link to it goes to the section's page elsewhere if it has one (Contribute: CONTRIBUTING.md on GitHub) and otherwise
disappears (`src/sections.js`), and the build leaves out the data only its pages read (`plugins/omit`). The wiki, the
Graph page and the search page are in every build.

## Data

The data is made for each build by scripts (Python 3, standard library only) from inputs fetched beforehand: an
atlas-lean checkout at a commit X, built with `lake build` (its own `.lake/packages/` holds Mathlib and Batteries),
the map's data folder that atlas-lean's site build writes at X (`dependencies/map/data/`, here DATA), and Lean core's
sources from X's toolchain (here LEAN_SRC, the folder holding `Init/` and `Std/`). The scripts fetch nothing; the only
programs they run are git, to read a checkout's commit, and optionally the toolchain's lean, for its
`--print-prefix`, both by absolute path (`--git`, default `/usr/bin/git`; `--lean`) and with an empty environment.
They write into a static folder, STATIC, which is copied into `static/` before `npm run build`; refresh in this order:

    scripts/refresh-graph-map.py --public --static STATIC --data DATA \
        --commit X --commit-date <ISO date of X> --pages-root graph/roadmap
    scripts/refresh-wiki.py --public --static STATIC --map-data DATA --repo <atlas-lean at X>
    scripts/build_search_index.py --public --static STATIC --graph-map DATA --atlas <atlas-lean at X> \
        --lean-src LEAN_SRC        # or --lean <toolchain>/bin/lean (the toolchain's binary, not elan's shim)

Every input must come from X: `build_search_index.py --public` stops when the map's pin, the wiki and the checkout
name different commits. Each script writes a manifest that names X: `dependencies/map/pin.json` (`commit`),
`wiki/manifest.json` (`source.commit`; `wiki/index.json` has `commit` too) and `search/manifest.json`
(`graph_map.commit`, `wiki.commit`, and the Atlas-Lean entry of `libraries`, beside Mathlib's, Batteries' and Lean
core's revisions).

The public build reads these paths, all under the site's base URL:

| Path | Written by | Read |
| --- | --- | --- |
| `dependencies/map/data/{index.json, search.json.gz, relations.json.gz, parts/*.json.gz}` | atlas-lean's site build (published there, not in `static/`) | by the Graph page and the wiki |
| `dependencies/map/data/{overview,wiki-pages,uses,moved}.json.gz` | `refresh-graph-map.py --public` | by the Graph page, the wiki and the 404 page |
| `dependencies/map/pin.json` | `refresh-graph-map.py --public` | at build time: the map's commit, date and pages root |
| `wiki/manifest.json` | `refresh-wiki.py` | at build time (the Learn page) |
| `wiki/index.json`, `wiki/f/**/*.json`, `wiki/p/**/*.json` | `refresh-wiki.py` | by the wiki, the search and the map |
| `search/manifest.json`, `search/vocab.json.gz`, `search/{w,g,l}/*.json.gz` | `build_search_index.py` | by every search box |
| `search/goals.json.gz`, `search-preview/{table.bin, vocab.json}` | `build_search_index.py`; the search prototype | only with Research (left out of the build otherwise) |

The internal build keeps its own copy of the map's data (`static/graph-map/<commit>/`, pinned by
`src/components/GraphMap/snapshot.json`); without `--public`, the scripts read and write that layout. After building
one build, run `npm run clear` before building the other in the same checkout: the build cache keeps the first
build's addresses.

`static/search-preview/` holds the small embedding table the open-problems search uses to match by meaning
(THIRD_PARTY_NOTICES.md).

## Old addresses

The old public site's addresses still lead somewhere: `roadmap/<path>.html` and `roadmap/<path>/index.html` open
`/wiki/<path>` (looked up in the map's moved lists first), `dependencies/map/index.html#…` and `coverage/` open the
Graph page with the same hash, `mathlib/<module>.html` opens Mathlib's documentation of the module, and `sources/…`
opens the file on GitHub; `mathlib/index.html` opens Use ATLAS, or Mathlib's documentation in a build without it.
`plugins/redirects` writes plain redirect pages for the entry points; `src/redirects.js` maps
the rest from the 404 page, and the home page sends the map's old `#part=` and `#result=` addresses on.

## Code

Pages are built from the components in `src/components/` (`Page`, `Band`, `Section`, `Cards`, `Columns`, `Buttons`,
`Note`), each styled in one section of `src/css/custom.css`; the palette and the font (Montserrat) are in
`src/css/brand.css`. The
search is one engine (`src/search/`) and one component (`src/components/search/`); `src/search/README.md` describes the
index. The wiki is in `src/components/wiki/` and `plugins/wiki/`, the map in `src/components/GraphMap/`.

## Licence

Apache License 2.0, as the rest of atlas-lean (LICENSE). Third-party works and their licences:
THIRD_PARTY_NOTICES.md, also shown on the site's Notices page.
