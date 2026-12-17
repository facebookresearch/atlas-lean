# The ATLAS website

The website of [ATLAS](https://github.com/facebookresearch/atlas-lean): the home page, the wiki (Learn), the Graph of
all Maths, the search and Use ATLAS, Contribute, and, when the Research section is on, the open problems and the
publications. It is a [Docusaurus](https://docusaurus.io/) 2 site.

## Reading the graph

An arrow points **from a prerequisite to what uses it**. In **Navigation → Display**, turn on **Syllabus** for a
sparse overview and **Edges** for the selection and the links between result cards. Both switches start off.

For example, open **Mathematical Physics → Fluid mechanics** and zoom in until you can see **Rotational fluid motion**
and **Thin-airfoil theory**. The Blasius theorem in Thin-airfoil theory uses the complex velocity potential in
Rotational fluid motion. That contributes to the grey arrow **Rotational fluid motion → Thin-airfoil theory**.
Select Thin-airfoil theory: the same arrow turns blue. Open it and zoom back out: the blue arrow still replaces
that grey one while the two parts are visible. Turning Edges off leaves the Syllabus overview.

- **Grey between parts:** Syllabus summarises links between children of the same open part. Thicker means more
  links; a dashed arrow means all of them are proof-only. For a pair linked both ways it keeps the stronger
  direction (ties use the part IDs). It keeps at most three prerequisites per child, each weighing at least a
  quarter of the strongest. It breaks cycles and drops shortcuts (A → C when A → B → C remains) and crowded
  routes. Zooming out can hide routes or close a group.
- **Blue between parts:** the selected part shows up to eight neighbours in each direction, ranked by the number
  of distinct results in the other part. This can reveal a link omitted from the overview, or leave a grey link
  outside the top eight. Links to the same closed tile combine in each direction; links inside it disappear.
- **Between result cards:** dashed arrows mean proof-only dependencies. Selecting a result hides the overview
  between parts and highlights its links, including faint shortcuts within its own part.

## Build

    npm ci
    npm run build          # writes build/
    npm run start          # a local server with live reload

The build needs the site's data in `static/` (below). Node 18 or later; the Website workflow builds with the runner's Node 20:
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
the map's data folder that the graph's render writes at X (`dependencies/map/data/`, here DATA; see
[Graph data](#graph-data)), and Lean core's sources from X's toolchain (here LEAN_SRC, the folder holding `Init/` and
`Std/`). The scripts fetch nothing; the only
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
| `dependencies/map/data/{index.json, search.json.gz, relations.json.gz, parts/*.json.gz}` | the graph's render ([Graph data](#graph-data); published beside the build, not in `static/`) | by the Graph page and the wiki |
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

## Graph data

The map's data (`dependencies/map/data/`) and the dependency catalog (`dependencies/index.json`) are the output of
AutoformBot's render of the graph at X, after a Lean build. Render in a dedicated checkout of X (`lean-facts` rewrites
pages and annotations: [What the tools own](../docs/graph/rules.md#what-the-tools-own)), with Python 3.11 to 3.14, uv
and the toolchain in `lean-toolchain`, in Bash:

```sh
(
set -euo pipefail
uv venv .venv
. .venv/bin/activate
uv sync --locked --project autoform --active
lake exe cache get
lake build MathlibExt.Combinatorics.Enumerative.Nontrivial1234_3412Classes
lake build MathlibExt.Combinatorics.Words.TernaryAbelianCubeFreeLowerBound
lake build MathlibExt CSLibExt PhyslibExt Domains WantedExt

scripts/checks/list_v2_modules.sh v2-modules.txt
python scripts/graph/sync_wiki.py mathlib-names build/mathlib-names.txt
lake env lean --run scripts/graph/dump_v2_dependencies.lean v2-modules.txt \
  build/mathlib-names.txt > v2-dependencies.jsonl
python scripts/graph/extract_v2_lean_dependencies.py \
  v2-dependencies.jsonl build/lean-dependencies.json \
  --registry build/mathlib-registry.json --names build/mathlib-names.txt
python scripts/graph/sync_wiki.py lean-facts build/lean-dependencies.json \
  --registry build/mathlib-registry.json
autoform check graph --lean-root .
python scripts/graph/cards.py moves build/card-moves.json
autoform render graph --output site-src --lean-root . \
  --require-declarations --ileans .lake/build/lib/lean
)
```

DATA is then `site-src/dependencies/map/data/`. `cards.py moves` checks the move ledger and writes the receipt
without which render keeps no moved address in the map ([Move ledger](../docs/graph/cards.md#move-ledger)).

## Publishing

The site is published by hand, from one commit X of `main`, with the Website workflow
(`.github/workflows/website.yml`; its header gives the data bundle's layout):

1. Make the data bundle `site-data.tar.gz` of X off GitHub, where the Lean build fits: `static/` holds what the three
   scripts under [Data](#data) write; `root/` holds the site's copies of the task lists, `tasks.json` and
   `graph-tasks.json` (agents pick from the [job list](../docs/contributing/picking-work.md#the-job-list) instead),
   `dependencies/index.json.gz` and the render's
   `dependencies/map/data/`.
2. Attach it to a release tagged `website-data-<X>`.
3. Run **Actions → Website → Run workflow** from `main` with X, the tag, the bundle's SHA-256 and a route: `pages`
   (Pages source: GitHub Actions) or `branch` (replaces the `gh-pages` branch).

The workflow checks the bundle and that every input names X, makes the public build, adds `root/` and checks the
result. It publishes only when the repository variable `WEBSITE_PAGES` is `true`, and never over a site built from a
later commit (the live `tasks.json` names its commit). `WEBSITE_UNRELEASED` lists paths of the built site that must
not exist yet, such as a section not released. The site must stay under 950 MB: GitHub Pages publishes at most 1 GB.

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
