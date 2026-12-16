# Search

One index, one engine, one component: every search on the site runs on the same files and
the same code, and each section presets it to what its readers want.

| Section | Page | Preset | Shows |
|---|---|---|---|
| Learn | `/wiki` | `learn` | topics and pages of the graph, explanations first |
| Research | `/open-problems` | `goals` | big goals only, filtered by area; optional matching by meaning |
| Use ATLAS | `/build` | `lean` | Lean declarations of Atlas-Lean and Mathlib (with Lean core and Batteries), by name, statement pattern or words |
| all | `/search` | `all` | everything, grouped: To learn, Big goals, In Lean, On the map; each group leads on to its section |

`/search?q=<query>` opens with a query, so a navbar icon or ⌘K can lead there; on a page with a
search box, `/` or ⌘K / Ctrl+K puts the cursor in it.

## Records

| Kind | From | Fields |
|---|---|---|
| `topic` | a folder of the graph (the map's data) | `id` (wiki page `/wiki/<id>`, map place `#part=<id>`), `title`, `field` |
| `result` | a result of the graph (the map's data) | `id` (wiki page, map place `#result=<id>`), `title`, `caption` (Theorem, Definition...), `status` (Lean stage, as the map has it), `lean` (declaration name), `field`, `folder` |
| `goal` | a problem from a published collection of open problems, named so by its Lean module or its place in the graph (Erdős problems, Kourovka Notebook, Scottish Book, Oberwolfach Reports, AIM problem lists, Open Problem Garden, The Open Problems Project, ...) | `title`, `collection`, `label` (e.g. `Kourovka Notebook 20.125`), `field`, `node` (wiki page and map place), `lean` (its main declarations); `weight`: optional, absent today, shown nowhere: how much of the agents' effort the goal gets, once goals are weighted |
| `goal` (hand-picked) | `src/examples/researchProblems.js`, in the browser | `title`, `question`, `url` |
| `paper` | `plugins/publications`, in the browser | `slug`, `title`, `area`, `teaser` |
| `decl` | Atlas-Lean (the map's Lean names, with file and statement from Atlas-Lean's sources), Mathlib, Lean core (`Init`, `Std.Data`), Batteries (the sources vendored in `third-party/`) | `name`, `library`, `declKind`, `status`, `sig` (statement, cut to 160 characters), `docstring` (first sentence), `file` and `line` (source link at the vendored revision), `node` and `title` (its graph result, for Atlas-Lean) |

Statuses come from the data and nowhere else: the map's stages for the graph and for Atlas-Lean
declarations (Proved, In Mathlib, Stated, Ready to prove, Ready to state, Waiting, Planned), and
three facts read from the Lean source: `theorem_wanted` (Proof wanted), `sorry` and
`@[deprecated]`. Mathlib, core and Batteries declarations carry no stage: their library says where
they are. Big goals show no status and no progress.

## Files (`static/search/`)

| File | Holds | Read |
|---|---|---|
| `manifest.json` | sources and revisions, counts, areas and fields, the first key of every shard | with the page (about 40 KB) |
| `goals.json.gz` | the big goals | with the pages that search goals (about 110 KB) |
| `vocab.json.gz` | the 30,000 most used words | to correct a misspelt word |
| `w/<n>.json.gz` | the word index, sorted by token: token -> postings | the shards of the words typed |
| `g/<n>.json.gz` | graph documents, in node id order, with each shard's folders and their titles | the shards of the results shown |
| `l/<n>.json.gz` | Lean declarations in name order (case-insensitive), with each shard's files | the shard of a name prefix, and the shards of the results shown |

Every file is gzip without Content-Encoding (as in `static/graph-map/`); `engine.mjs` inflates it
in the browser. Each is well under 5 MiB (the largest are about 110 KB). A
posting is `doc * 32 + library * 8 + length * 2 + strong`: `strong` when the word is in the title
or the Lean name (not only in the docstring or the statement), `length` how long that title or
name is (0: up to 3 words, 1: up to 6, 2: up to 10, 3: longer), `library` the Lean library;
postings are delta-encoded.

## Ranking

1. The query is read as a Lean name (`Nat.Prime`, `two_le`: no spaces, with dots, underscores or
   capitals), a statement pattern (Lean symbols such as `≤ ∑ ∣ ⁻¹`: each becomes the word Mathlib
   names use for it, `le sum dvd inv`; one-letter variables are dropped), or words.
2. Each word is looked up with its plural or singular; the word being typed also by prefix (the
   16 most used words it begins); a word missing from the index by near spellings among the most
   used words (one edit, two from 8 letters).
3. A document scores, for each word, its best variant: `idf × (1 if in the title or Lean name,
   else 0.35) × length factor (1, 0.9, 0.78, 0.66) × variant weight (exact 1, plural 0.9, prefix
   0.75, near spelling 0.6)`, summed over the words. Documents with every word come first; when
   none has them all, those with the most, with a note.
4. A Lean name is also looked up by prefix in the name-sorted shards: an exact name ranks first,
   then names that start with it, shorter first.
5. The best candidates are read from their shards, and the final order weighs an exact title,
   deprecated declarations (lower), and the section's preference (Learn: topics, then pages the
   wiki shows in full).

Goals, papers and the hand-picked problems are few, so they are matched in the page by the same
words (titles count more); on `/open-problems` matching by meaning adds the embedding similarity
of the query to each goal's title (`meaning.mjs`).

## Rebuild

From `website/`, with an atlas-lean checkout built by `lake build` (its `.lake/packages/` holds
Mathlib and Batteries at the revisions of `lake-manifest.json`):

    scripts/build_search_index.py --atlas ~/atlas-lean --lean-src LEAN_SRC   # about 2 minutes, standard library only

It reads the map snapshot the Explorer uses (`src/components/GraphMap/snapshot.json`), the wiki
manifest, Atlas-Lean's sources, Mathlib and Batteries from the checkout's own `.lake/packages/`, and Lean
core's sources (`--lean-src`, or the prefix the toolchain's lean binary prints, `--lean <absolute path>`). It
fetches nothing; git and lean run by absolute path with an empty environment. Rebuild after refreshing the map or
wiki snapshot, or when Atlas-Lean moves to a new Mathlib.

`scripts/lean_decls.py` reads declarations from Lean source without Lean: namespaces, sections,
attributes, aliases, `theorem_wanted`, and the names `@[to_additive]` makes (with Mathlib's own
name-guessing rules). It leaves out private declarations, instances and examples, and the names
`@[simps]` or structure fields make. For a name `@[to_additive]` makes, the index shows where the
name comes from instead of a statement.
