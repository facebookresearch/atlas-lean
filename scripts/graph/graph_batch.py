#!/usr/bin/env python3
"""Make and check a graph-sync batch: the pull request that brings the wiki in step with all the Lean merged into
`main` since the last batch (docs/graph/maintaining.md, Graph-sync batches).

    python3 scripts/graph/graph_batch.py make [--base REV] [--bodies FILE] [--merged FILE] [--body FILE] [--held FILE]
        [--withhold FILE] [--release AF@PR:STATING=DECL[,DECL...]]...
    python3 scripts/graph/graph_batch.py verify REV [--bodies FILE] [--merged FILE] [--body FILE]
    python3 scripts/graph/graph_batch.py refresh REV
    python3 scripts/graph/graph_batch.py base [REV]

make runs on a clean checkout of `main`, after the cutover to a file an entity (scripts/graph/fragments.py), and commits
the batch on top of it: one commit that changes only placements' files under graph/taxonomy/, pages and folder pages
under graph/roadmap/ and rows' files under graph/links/. It starts from the commit the last batch brought the graph up
to, which the batch commit names in its `Graph-sync-through:` trailer, or from --base, which may start earlier, never
later. It first places the modules the Lean added since then that nothing places (see placement_plan): as a merged pull
request's `Place:` line asks, else where the module whose declarations it took was placed, as a proof takes its wanted
statement; and it drops the place of each module that no longer exists. It links each planned page that a merged pull
request's `Graph:` line names to the one declaration that pull request adds in the page's topic and that could state it,
and gives no page to the declarations that may state a named planned page it cannot link so (see link_plan). It then
runs `sync_wiki.py declarations` scoped to every Lean change since that commit, on main's wiki with those links (see
synthetic_base); when that writes nothing, as for Lean that only edits docstrings or adds declarations the batch
withholds, it commits nothing, says so, and leaves the next batch to start from the same commit. It stops before it
commits when a page it writes holds a math delimiter that does not pair, as the site's check would find it, which the
page did not have on main, and warns of a math span there that opens or closes on a space, which the site shows as typed
(see math_issues); it then checks the commit it made as verify does. --body writes a description for the pull request.

--release, which make takes more than once, gives pages to some of the declarations the batch withholds for a planned
page it leaves for an editor, which the editor's split of the page needs first: AF is the page's article id, PR the
number of the open pull request that narrows the page and links it to the declaration that states it, STATING that
declaration, which stays withheld, and each DECL a declaration the batch then gives a page all the same, while the page
stays planned (see release_plan). make refuses a declaration that the batch does not withhold for the page; a STATING
that the release would give a page, that the batch does not withhold for the page, or that another release names too
or gives a page, as a declaration has one page; a page that the batch does not leave for an editor or whose row at the
base is no planned page's; a page released twice; a declaration that another page left for an editor withholds without
releasing it; and a pull request that has merged already. A page created after the base, which has no row there, is
released when the batch leaves it for an editor, unless a file under graph/links holds its article id at the base,
which make refuses. The batch commit
records each release in a `Graph-sync-release:` trailer, which verify reads. Every split pull request is refreshed after
the batch merges, with main merged in, and re-approved at its new head; make and verify say whose refresh conflicts
with the batch in the page's row (see split_conflicts).

--held names a hold list: a file of article ids, one a line, with blank lines and `#` comments (see read_held). A
planned page on it that a merged pull request's `Graph:` line names is never linked: the batch leaves it for an editor,
withholding the declarations that may state it as for any page it leaves so, and --release refuses it. The batch
commit records each such page in a `Graph-sync-held:` trailer, which verify and every read of an earlier batch take
the hold list from; an id on the list that no such line names changes nothing.

--withhold names declarations to give no page by request: a file of Lean declaration names, one a line, with blank
lines and `#` comments (see read_withhold), each of which the batch would give a new page, which the scoped sync then
withholds as it withholds those that may state a planned page left for an editor. make refuses a name that is no
declaration where the batch is made, that the batch withholds for such a page already, that the file names twice, or
that the batch would give no new page anyway, and one that a release (--release) gives a page. The batch commit records
each in a `Graph-sync-withheld:` trailer, sorted by name, which verify reads them from, and the description names
them.

verify checks that a commit is such a batch, made on main's first-parent history after the cutover, starting no later
than where the last batch before it ended, and exactly what make writes: its placements' files are main's, with those
the placement plan writes, in the bytes every writer writes (fragments.placement_bytes), and without those it drops, and
the scoped check (`sync_wiki.py declarations --check`) finds its wiki in step, with changes that are exactly what the
sync writes once the planned pages of the link plan are linked, giving pages to what its `Graph-sync-release:` trailers
release, leaving unlinked the planned pages its `Graph-sync-held:` trailers hold, fresh article ids aside. Run it from
an up-to-date checkout of `main`: it runs the sync of the commit the batch was made on, which must be one of main's own
states; from a newer main, it also checks that the batch still merges into it cleanly, a file git cannot merge being one
entity both sides change, a real conflict (merge_to_check), and that the scoped check finds nothing the merge breaks. It
refuses a batch made before the cutover, and a refresh of one, which no longer merge into main (made_after). Like make,
it refuses a batch with a page that holds a math delimiter that does not pair, which the page did not have on the commit
the batch was made on, and warns of a math span there that opens or closes on a space (math_issues). It then prints the
description it recomputes, every list in full, which the batch's reviewer reads instead of the pull request's (--body
writes it as make does, its longest lists in short form when it would pass BODY_LIMIT, and, past it still, with the
planned pages that an earlier merged batch left for an editor the same way counted under that batch, see earlier_left,
and, past it even so, with every planned page left for an editor given by its article id and the pull requests that name
it, on a line for each kind of reason).

refresh gave the pull request of a batch made before the cutover a head that merged again once main had written
placements beside the batch's in scripts/taxonomy.json, which git cannot merge line by line: a merge whose first parent
was the pull request's head, so that pushing it fast-forwarded the branch, and whose second was main's HEAD, its tree
always the batch's own merge into main, the tree `git merge-tree` writes for the batch and main, with
scripts/taxonomy.json merged placement by placement from the batch's `Graph-sync-through:` commit, the batch's own
placement edits written onto main's file as make wrote them (see refreshed_tree), and its message refresh_message's.
Since the cutover, refresh writes nothing, and says why (run_refresh): a batch made after it needs no refresh, each of
its placements and rows a file of its own, which git merges alone, so that a file git cannot merge is one entity both
sides change, a real conflict, for which the batch is made again; and a batch made before it no longer merges into
main. A batch merged through such a refresh before the cutover counts as merged once each refresh is re-checked as
exactly what refresh wrote, tree and message (see check_refresh), while base, make and verify stop on any merged head
after the last batch's `Graph-sync-through:` commit whose message's first line is a refresh's subject but that fails
that check, unless scripts/graph-batch-resolved.txt, a code-owned list read from the main being checked, names its
merge with a reason, or, for a legacy refresh, a `legacy-refresh` line names it, which re-checks it as one (see
refresh_claim, merged_batch, resolved_merges, last_batch, RETIRED_PATH). Every git command the
tool runs reads git's defaults for the settings that change a merge or a checkout (see pin_git), every command first
refuses an active line in $GIT_DIR/info/attributes (see runner_preflight), and every merge takes attributes from the
tree alone and refuses a configured merge driver it would reach (see merge_run), so a runner's configuration does not
change its results. It needs git 2.43 or later (see GIT_MINIMUM).

A batch's pull request may also trail main, its head a chain of merges of main made by hand: each such trailing merge
has two parents, the first the batch or the trailing merge before, never a refresh, the second a commit of main's
first-parent history after the one the first parent stands on; the first line of its message is `Merge main at M12 into
the graph-sync batch B12`, the first 12 digits of that second parent and of the batch (trail_subject), a label the
parents must bear out, and its message carries the batch's trailers, byte for byte (batch_claim), so that the batch
still ends at its own `Graph-sync-through:` commit. A batch merged through such a chain counts as merged, as through a
refresh, once each trailing merge is re-checked from git alone (check_trail): every file `git merge-tree` merges cleanly
from its two parents is the merge's, byte for byte and mode for mode, and each file it cannot merge is a folder page
under graph/roadmap/, or, between commits from before the cutover, a links file under graph/links/ or
scripts/taxonomy.json, with its parents' mode, resolved as the exact three-way merge of the two parents' files from
their merge base (merge_problem): the taxonomy byte for byte as refresh wrote that merge (merge_placements); a links
file's rows by article id, raw lines each as many times as the merge gives them, in any order; a folder page's entries,
its non-blank lines, likewise counted, as the merge base's with what either side adds and without what either removes,
in the order each side gives them. A key, an article id or an entry that the two sides change differently, or that one
removes while the other changes it, is a conflict no trailing merge resolves, and so is a folder page whose entries one
side reorders, as no merge keeps both sides' orders; so, since the cutover, is a placement's or a row's file git cannot
merge, one entity both sides change, and a trailing merge across the cutover is refused, as the batch is made again.
base, make and verify stop on a merged head whose message's first line is a trailing merge's but that fails these
checks, as on a refresh's
claim, and on one whose message carries a batch trailer, a `Graph-sync-` key in its trailer block, but that is neither a
batch, a refresh of one nor a trailing merge of one, unless scripts/graph-batch-resolved.txt names its merge (see
trail_claim, trail_links, merged_batch). Every read of main's batches takes a pull request's head as the second parent
of the merge that landed it: a batch's pull request lands with a merge commit, as the merge queue lands it, never
squashed or rebased, which no read of main's batches would see. verify takes a trailing head for neither a batch nor a
refresh, and refuses it: before one lands, base, run on its landing simulated, re-checks each of its trailing merges as
it will once the chain has landed, and a code owner certifies it (docs/graph/maintaining.md, "Trailing merges").

The cutover changed what a batch writes, not how main's history reads: every read of a commit's taxonomy and rows reads
it in its own layout, and a batch, a refresh or a trailing merge from before the cutover is re-checked by the rules of
its time, which the layout of the states of main it stands on tells (see TAXONOMY_PATH, legacy).

base prints the last batch on REV (`HEAD` by default) and the commit the next batch starts from: where the last batch
ended, or, when newer, the newest state of main's first-parent history the graph was synced through outside a batch, as
a cut's sync run syncs it with no `Graph-sync-through:` trailer, which a `synced` line of
scripts/graph-batch-resolved.txt records with a reason (synced_points, next_start), read from the main being checked,
this clean checkout of upstream main; make starts there by default, and make and verify refuse a batch that starts after
it.

make and verify read the descriptions of the pull requests merged since the base with `gh`, unless --bodies gives them
as JSON (see read_bodies), which may withhold a description, as a `withhold-pr` line of scripts/graph-batch-resolved.txt
does for the pull request it names, such as one whose change is reverted, with why (withheld_pulls): its pull request's
`Place:` and `Graph:` lines then count for nothing. A description is untrusted text: only its `Place:` lines and the
article ids of its `Graph:` lines are read, those GitHub's rendering shows as lines of plain text (visible_lines), none
of a description edited after the merge or given with no rendering (see parse_place, graph_claims); a `Place:` line
counts only for a module that the pull request's own merge changed, that no placement covers and that has no page
outside that topic yet, under a field or subfield the taxonomy has, and an article id only for a planned page of main's
wiki.

make and verify find those pull requests from the merge queue's merges on main's first-parent history, whose first line
is `Merge pull request #N from …` (merged_pull_requests). On a main that merges some otherwise, as a squash of one
parent or within a merge of integrated trees, --merged gives the list of every pull request the batch's range merged,
each with its commit (read_merged), which adds them: verify needs the list make took. scripts/landing/merged_list.py writes it
from git's history (merged_list.merged_entries): the first-parent history's merge queue's merges and squashes,
`Squashes #N at <commit>`, and, for each merge of integrated trees there, those on its second parent's own first-parent
line, by the same rules; a merge of trees within one stops it, unless it is a landing onto an older main, cut and carried,
which gives its own second parent's line, or one that brings no pull request (such as an internal landing,
`Merge: …`), which gives nothing. make and verify take the same entries from git and
refuse a list that is not exactly them, by number, commit and kind (a `fix-squash` may stand for a squash), as well as
one that names a commit outside the range or twice, a merge that is not that pull request's, a fix-merge whose second
parent is no review fix, a squash that is not that pull request's squash, or that is not oldest first; a pull request
merged twice is listed twice. With --merged, every description comes from --bodies, which make
and verify then require: it gives an entry for every pull request merged in the range, and the rendering of every
description it does not withhold (merged_bodies). A batch's own pull request lands as a merge queue's merge whose
second parent is its head, never as a fix-merge, a squash or within a merge of trees: base, make and verify take the
second parents of those merges for the heads that may be batches (merged_heads).

Run it with a Python that has Autoform installed, as sync_wiki.py.
"""

from __future__ import annotations

import argparse
import functools
import html.parser
import json
import marshal
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import tomllib
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace

if __package__:
    from . import fragments
    from . import generate_wiki as wiki
    from . import graph_folder
    from ..landing import merged_list as listing
    from . import page_markup
    from . import sync_wiki as sync
else:
    # The list of merges lives in scripts/landing/.
    for _folder in ("landing",):
        if str(Path(__file__).resolve().parents[1] / _folder) not in sys.path:
            sys.path.append(str(Path(__file__).resolve().parents[1] / _folder))
    import fragments
    import generate_wiki as wiki
    import graph_folder
    import merged_list as listing
    import page_markup
    import sync_wiki as sync

# The graph's data before the cutover to a file an entity (scripts/graph/fragments.py), the legacy layout: the
# taxonomy, its placements included, in scripts/taxonomy.json, and the rows of each subject in a links file,
# graph/links/<Area>.jsonl (LEGACY_LINKS_FILE). Since the cutover, a placement is a file of its own,
# graph/taxonomy/<module>.json (PLACEMENT_FILE), and so is a row, graph/links/<id[3:5]>/<id>.json
# (sync_wiki.LINKS_FILE), which git merges one by one: a conflict there is one entity changed on both sides, a real
# one. Every read of a commit's taxonomy and rows reads it in its own layout (taxonomy_at, link_rows), and what a
# batch, a refresh or a trailing merge may hold goes by the layout of the states of main it stands on (legacy): before
# the cutover, a batch changed scripts/taxonomy.json and links files (batch_path), a refresh merged that file
# placement by placement (refreshed_tree), and a trailing merge resolved it and links files as well as folder pages
# (check_trail), all of which base, make and verify re-check as they did; after it, a batch changes placements' and
# rows' files, needs no refresh (run_refresh), and a trailing merge resolves folder pages alone. A batch made before
# the cutover, a refresh or a trailing merge across it, and a merge of a batch into a main in the other layout are
# refused (made_after, merge_to_check): main no longer has the files such a batch changes, and the batch is made
# again on the newer main. make writes the new layout alone, refusing a main from before the cutover.
TAXONOMY_PATH = fragments.LEGACY_TAXONOMY
# The code-owned list of the merges of main that base, make and verify pass over though a re-check refuses them
# (resolved_merges): a line a merge, its full commit name, one space and why it is resolved; of the states of main the
# graph was synced through outside a batch (synced_points): a line `synced`, a space, the commit and why; of the merged
# pull requests whose descriptions a batch applies no line of (withheld_pulls): `withhold-pr`, the number, why; and of
# the merges of legacy refreshes (RETIRED_PATH): `legacy-refresh`, the merge, why.
RESOLVED_PATH = "scripts/graph-batch-resolved.txt"
RESOLVED_LINES = {"synced": re.compile(r"synced ([0-9a-f]{40}) (\S.*)"),
                  "withhold-pr": re.compile(r"withhold-pr ([1-9][0-9]*) (\S.*)"),
                  "legacy-refresh": re.compile(r"legacy-refresh ([0-9a-f]{40}) (\S.*)"),
                  "merge": re.compile(r"([0-9a-f]{40}) (\S.*)")}
# What a refusal of the batch, or of its refresh, asks of whoever runs the tool.
NEW_BATCH = "make a new batch from a fresh main"
# Every setting of git's configuration that changes what `git merge-tree` writes, given explicitly as git's own
# default, so that a runner's configuration cannot change a merge's tree or its conflicts (merge_run): rename detection
# (merge.renames, merge.directoryRenames, merge.renameLimit, and diff.renames and diff.renameLimit behind them),
# renormalization (merge.renormalize, and core.autocrlf and core.eol behind it), the driver of a file with no merge
# attribute (merge.default), the conflict style, and the attributes file outside the tree (core.attributesFile).
# merge-tree reads no diff.algorithm, and every diff the tool reads passes --no-renames.
MERGE_CONFIG = (("merge.renames", "true"), ("merge.directoryRenames", "conflict"), ("merge.renameLimit", "7000"),
                ("merge.renormalize", "false"), ("merge.default", "text"), ("merge.conflictStyle", "merge"),
                ("core.attributesFile", "/dev/null"))
MERGE_SETTINGS = tuple(part for key, value in MERGE_CONFIG for part in ("-c", f"{key}={value}"))
# The settings that change how git checks a tree out and compares files with it, git's defaults on Linux: line ends
# (core.autocrlf, core.eol) and the attributes of a tree that is not the one checked out (attr.tree; empty, it names
# none). With MERGE_CONFIG, every git command the tool and the sync it runs read them after the runner's own
# (pin_git), so that verify's checkouts and scoped checks are every runner's.
CHECKOUT_CONFIG = (("core.autocrlf", "false"), ("core.eol", "lf"), ("attr.tree", ""))
# The oldest git the tool runs with (runner_preflight): every merge passes `git --attr-source` (merge_run), which is
# new in git 2.41, and git 2.43 fixed merge-tree's crash with it. Merge-tree's --write-tree mode is new in 2.38, and
# GIT_CONFIG_COUNT and `rev-parse --path-format` in 2.31.
GIT_MINIMUM = (2, 43)
# The merge drivers a merge reaches by name whatever the attributes say: merge.default's and git's own, which a
# configured driver of the same name would replace (merge_outside).
BUILTIN_DRIVERS = frozenset({"text", "binary", "union"})
# The docstring baseline the scoped sync wrote until it read docstring changes from git alone, which nothing reads now.
# Main's batches from before main dropped it change it and stay readable, but a file main restores later is no
# historical one (before_retirement): a batch may change it as a regular file that it and the commit it was made on, a
# state of main from before then, hold so (batch_of); a trailing merge may keep it, with any bytes, as a regular file
# that it and its two parents, main's from before then, hold so (check_trail); every merge into a main from after then
# leaves it as main has it, absent or restored (leaves_main_retired); and a legacy refresh, one written before main
# dropped it, which read and wrote it on such states (legacy_problem), is re-checked once a `legacy-refresh` line lists
# its merge, its tree with the file as it holds it and its message unread (merged_batch, check_refresh). Any other
# refresh of a batch that holds it fails closed: the batch is made again. Remove this, and what reads it, only once
# base, make and verify pass on main without it: verify of a batch reads the batch before it too (last_batch of its
# through), so verify of the first batch made without the file still needs it.
RETIRED_PATH = "scripts/wiki-sync.json"
BASE_TRAILER = "Graph-sync-base"
THROUGH_TRAILER = "Graph-sync-through"
TRAILER = re.compile(rf"({BASE_TRAILER}|{THROUGH_TRAILER}): ([0-9a-f]{{40}})")
# A line of a commit message's trailer block (trailer_lines): a key of letters, digits and `-`, a colon, its value.
TRAILER_LINE = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]*:.*")
# The characters git's isspace takes as white space (sane_ctype in git's ctype.c), the only ones a blank line holds and
# the only ones trimmed off a trailer, its value or a message: no other character, U+00A0 or U+3000 among them, is.
GIT_SPACE = " \t\r\n"
RELEASE_TRAILER = "Graph-sync-release"
# A release, as --release and the `Graph-sync-release:` trailer write it: a planned page's article id, the number of the
# pull request that narrows the page and links it, the declaration it links the page to (STATING), and the declarations
# the batch withholds for it that it gives pages all the same, Lean names with no comma or space (Release).
RELEASE = re.compile(r"(af_[0-9a-f]{24})@([1-9][0-9]{0,8}):([^\s,=:]+)=([^\s,]+(?:,[^\s,]+)*)")
# A planned page on a hold list (--held, read_held), which the batch leaves for an editor: one trailer a page, its
# article id, in the order of the ids (held_trailers).
HELD_TRAILER = "Graph-sync-held"
# A line of a hold list: an article id, maybe followed by blanks and a `#` comment.
HELD_LINE = re.compile(r"(af_[0-9a-f]{24})(?:[ \t]+#.*)?")
# A declaration given no page by request (--withhold, read_withhold): one trailer a declaration, its Lean name, sorted
# by name (withheld_trailers); and a line of a --withhold file: a name, maybe followed by blanks and a `#`
# comment.
WITHHELD_TRAILER = "Graph-sync-withheld"
WITHHELD_LINE = re.compile(r"([^\s#][^\s]*)(?:[ \t]+#.*)?")
# The batch's trailer keys, spelt as make writes them, and the prefix, in any case, that a key a batch's trailer block
# may hold only as one of them (trailer_lines).
BATCH_TRAILERS = frozenset({BASE_TRAILER, THROUGH_TRAILER, RELEASE_TRAILER, HELD_TRAILER, WITHHELD_TRAILER})
TRAILER_FAMILY = "graph-sync-"
# The first line of a batch commit's message, followed by the first 12 digits of the commit it was made on.
SUBJECT = "Sync the graph with the Lean merged up to "
# The first line of a refresh's message (refresh_subject): then the first 12 digits of the batch, " with main at " and
# those of the commit of main it merges.
REFRESH_SUBJECT = "Refresh the graph-sync batch "
# A refresh's whole first line, as refresh_subject writes it: what makes a merged head a refresh's claim (merged_batch).
REFRESH_ENVELOPE = re.compile(rf"{re.escape(REFRESH_SUBJECT)}[0-9a-f]{{12}} with main at [0-9a-f]{{12}}")
# The first line of a trailing merge's message (trail_subject), a merge of main into a batch's pull request made by
# hand: then the first 12 digits of the commit of main it merges, " into the graph-sync batch " and those of the batch.
TRAIL_SUBJECT = "Merge main at "
# A trailing merge's whole first line, as trail_subject writes it: what makes a merged head a trailing merge's claim
# (merged_batch).
TRAIL_ENVELOPE = re.compile(rf"{re.escape(TRAIL_SUBJECT)}[0-9a-f]{{12}} into the graph-sync batch [0-9a-f]{{12}}")
# A links file of the legacy layout, and a placement's file, as fragments.placement_path names one: in either folder,
# graph/ or blueprint/ (graph_folder), as every path read in the checkout's folder is (seen).
LEGACY_LINKS_FILE = graph_folder.either(r"{folder}/links/[^/]+\.jsonl")
PLACEMENT_FILE = graph_folder.either(r"{folder}/taxonomy/(?:[A-Za-z0-9_]+/)+[A-Za-z0-9_]+\.json")
# The files a trailing merge may resolve when git cannot merge them, each as the three-way merge of its two parents'
# files (check_trail): folder pages (FOLDER_PAGE); and, between commits from before the cutover, links files and the
# taxonomy too (TRAIL_PATHS). In either folder, graph/ or blueprint/ (graph_folder).
FOLDER_PAGE = graph_folder.either(r"{folder}/roadmap/(?:[^/]+/)*README\.md")
TRAIL_PATHS = re.compile(rf"{FOLDER_PAGE.pattern}|{LEGACY_LINKS_FILE.pattern}|{re.escape(TAXONOMY_PATH)}")
REPOSITORY = "facebookresearch/atlas-lean"
# A merged-PR list (--merged, read_merged): its schema, and the kinds of commit that merge a pull request.
MERGED_SCHEMA = "atlas-merged/v1"
MERGED_KINDS = frozenset({"merge", "fix-merge", "squash", "fix-squash"})
# How the message of a review fix starts: a commit of one parent, the pull request's head, that a `fix-merge` merges in
# its place (read_merged); the merge queue's merge's first line; and the first line of a pull request's squash on main:
# its number, then the head it squashes. merged_list.py, whose walk read_merged takes, holds the one copy of each.
REVIEW_FIX = listing.REVIEW_FIX
MERGE = listing.MERGE
SQUASH = listing.SQUASH
PLACE = re.compile(r"Place:[ \t]*(.*?)[ \t]*")
GRAPH = re.compile(r"Graph:[ \t]*(.*?)[ \t]*")
# An article id on a `Graph:` line: `af_` and 24 lower-case hexadecimal digits, a word of its own; and one alone.
ARTICLE = re.compile(r"(?<![0-9A-Za-z_])af_[0-9a-f]{24}(?![0-9A-Za-z_])")
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
# A word on a `Graph:` line that starts as an article id does, in any case, which gets a note when it is none; and a
# `Graph:` line's label in any case, which counts only as written.
ARTICLE_LIKE = re.compile(r"(?<![0-9A-Za-z_])[Aa][Ff]_[0-9A-Za-z_]*")
ANY_CASE_GRAPH = re.compile(r"(?i:graph):[ \t]*(.*?)[ \t]*")
# The kinds of a result. A planned page that records one links only a theorem or a lemma, and one that records another
# kind (sync_wiki.KINDS) states a definition, and links only a definition.
RESULT_KINDS = frozenset({"theorem", "lemma"})
# What the wiki's own extension on a planned page's row may hold for a batch to link the page: its kind and its
# counterparts, which a linked row does not carry (docs/graph/cards.md), and its seed, which it keeps.
LINKABLE = frozenset({"kind", "counterpart", "seed"})
# The opening of a fenced code block: at most three spaces, then a run of three or more backticks or tildes.
FENCE = re.compile(r" {0,3}(`{3,}|~{3,})")
# The markers that open a list item, a quotation, a heading or a table row, whose lines GitHub shows in an element of
# their own: a line after them is read for the notes on lines left out.
BLOCK_MARKERS = re.compile(r"(?:>[ \t]?|[-*+][ \t]+|\d{1,9}[.)][ \t]+|#{1,6}[ \t]+|\|[ \t]*)*")
# Emphasis or code around a line's label, which GitHub shows as markup, not as a line of plain text: the line is read
# for the notes on lines left out too.
LABEL_MARKUP = re.compile(r"[*_`]+((?:Place|Graph):)[*_`]*")
PLACE_VALUE = re.compile(r"(?P<module>\S+)[ \t]+->[ \t]+(?P<to>\S+)(?:[ \t]+\|[ \t]+(?P<title>\S.*))?")
# The first line of a placement entry of scripts/taxonomy.json: two spaces, then the module as a JSON string.
PLACEMENT_START = re.compile(r'  "(?:[^"\\]|\\.)*": ')
# A module of the five libraries, as scripts/taxonomy.json keys it: a path of Lean identifiers, without `.lean`.
MODULE = re.compile(r"[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)+")
TITLE_LIMIT = 160
# The most UTF-8 bytes a batch's description holds, its longest lists in short form beyond it (describe): GitHub takes
# at most 65,536 characters in a pull request's body, and the tools that open the batch's pull request may count bytes
# and take fewer; 58,000 bytes keeps a margin for both and for the merges between make and the pull request.
BODY_LIMIT = 58000
# A math span that opens or closes on a space, such as `$G = $`, which Arithmatex does not take as math (no space just
# inside either `$`, its rule), so the site shows both signs, and which the site's check may let pass, as it looks for
# TeX beside a `$`. A `$` right before a digit is a price's, as in "$5, or $6".
SPACED_MATH = re.compile(r"\$(?:\s[^$]*|[^\s$][^$]*\s)\$(?!\d)")
# The same at the end of a run of text that math follows, as in `$b $c$`: the `$` that would close it opens that math.
SPACED_OPEN = re.compile(r"\$(?!\d)(?:\s[^$]*|[^\s$][^$]*\s)\Z")
# What a topic title from a description may not hold: Markdown and HTML that the site, a folder page or the batch's
# description would read as more than text, and GitHub's mentions and references.
UNSAFE = set("<>[]{}|`\\@#")
# Module names that say nothing of a module's topic: a topic titled after the folder holding them instead.
GENERIC = {"Basic", "Defs", "Lemmas", "Main", "Core", "Instances", "Results", "Theorems", "Statement", "Statements",
           "Definitions", "Properties", "Wanted"}
# The sync's report sections (sync_wiki.REPORT) that ask an editor for something, by kind.
EDITOR_ITEMS = ("parts", "replaced", "appended", "unlisted", "unassigned", "unindexed", "stale_duplicates")
# The identity and date of the commits made only to compare with (synthetic_base, verify_commit's merge), never pushed:
# fixed, so that they need no configured identity and the same inputs give the same commits.
LOCAL_IDENTITY = {"GIT_AUTHOR_NAME": "graph_batch.py", "GIT_AUTHOR_EMAIL": "graph-batch@example.invalid",
                  "GIT_AUTHOR_DATE": "2000-01-01T00:00:00Z", "GIT_COMMITTER_NAME": "graph_batch.py",
                  "GIT_COMMITTER_EMAIL": "graph-batch@example.invalid", "GIT_COMMITTER_DATE": "2000-01-01T00:00:00Z"}


class BatchError(RuntimeError):
    """What stops make or verify, said for whoever runs them: what is wrong (*why*) and, if given, what to do about it
    (*advice*, after *joint*), which merged_batch leaves out when it reports the problem of a merge that is no one's
    to fix by that advice."""

    def __init__(self, why: str, advice: str = "", joint: str = "; ") -> None:
        super().__init__(f"{why}{joint}{advice}" if advice else why)
        self.why = why


class RunnerError(BatchError):
    """What stops the tool for a reason of the runner's, not of the commits it checks (merge_outside): never a merged
    claim's problem, so that it stops base, make and verify alike, even for a merge listed as resolved."""


def git(*args: str, data: bytes | None = None) -> bytes:
    """What a git command run at the repository's root prints (see sync_wiki.git)."""
    return sync.git(*args, data=data)


def git_text(*args: str, data: str | None = None) -> str:
    """git's output as text, its input given as text (merged_list.merged_entries)."""
    return git(*args, data=None if data is None else data.encode()).decode("utf-8", "replace")


def commit_of(rev: str) -> str:
    return git("rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}").decode().strip()


def is_ancestor(older: str, newer: str) -> bool:
    """Whether the commit *older* is an ancestor of *newer*, as `git merge-base --is-ancestor` answers: 0 yes, 1 no.
    Any other exit is git's failure, not an answer: RunnerError, the runner's, never a commit's."""
    result = subprocess.run(["git", "-C", str(wiki.ROOT), "merge-base", "--is-ancestor", older, newer],
                            capture_output=True)
    if result.returncode not in (0, 1):
        raise RunnerError(f"git merge-base --is-ancestor {older} {newer} failed (exit {result.returncode}: "
                          f"{result.stderr.decode('utf-8', 'replace').strip()}): git itself failed, which says nothing "
                          "of the commits")
    return result.returncode == 0


@functools.cache
def mainline(head: str) -> frozenset[str]:
    """The commits of *head*'s first-parent history: the states `main` has had, each one checked as a whole by the
    merge queue, unlike the commits of a merged pull request's branch."""
    return frozenset(git("rev-list", "--first-parent", head).decode().split())


# The trees seen gave, by repository, commit and folder: only for a commit named by its full id, which never changes.
_SEEN: dict[tuple[str, str, str], str] = {}


def vault() -> str:
    """The wiki's folder of the checkout at the repository's root, graph or blueprint (graph_folder): the folder the
    batch writes in, and in which it reads every commit (see seen)."""
    return sync.wiki_folder()


def roadmap_path(page: str = "") -> str:
    """The path from the repository's root of *page*, a path below the roadmap, in the checkout's folder (vault); the
    roadmap's own folder, with a final slash, for none."""
    return f"{vault()}/{graph_folder.ROADMAP}/{page}"


def links_folder() -> str:
    """The links folder, from the repository's root, in the checkout's folder (vault)."""
    return f"{vault()}/links"


def seen(commit: str) -> str:
    """*commit* (or a tree) as a tree-ish whose wiki is in the checkout's folder: itself when it is, else its tree with
    its folder renamed (graph_folder.laid_out). Every read of a commit's files goes through it, so that a commit from
    before the move to graph/ and one after it name each page by the same path."""
    name = vault()
    key = (str(wiki.ROOT), commit, name)
    if key in _SEEN:
        return _SEEN[key]
    try:
        found = graph_folder.laid_out(commit, name, run=git)
    except graph_folder.FolderError as error:
        raise sync.GitError(str(error)) from None
    if re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit):
        _SEEN[key] = found
    return found


def read_as(commit: str, path: str, raw: bool) -> str:
    """The tree-ish to read *path* at *commit* from: *commit* in the checkout's folder (seen) for a path in the wiki's
    folder, given in the checkout's layout; *commit* itself for any other path, and for any path when *raw*: a path
    git gave for that commit as it is, from `git merge-tree`, `git diff-tree` or `git ls-tree` of the commit itself,
    names its own folder, which a commit from before the move to graph/ has as blueprint/ (check_trail)."""
    return commit if raw or not graph_folder.under(path) else seen(commit)


def blob(commit: str, path: str, raw: bool = False) -> bytes | None:
    """The bytes of the file *path* at *commit*, or None if it has no file there, as `git ls-tree` says without
    failing: no entry, or a directory. A path in the wiki's folder is read in the checkout's folder (seen) unless
    *raw*, a path git gave for *commit* itself (read_as)."""
    commit = read_as(commit, path, raw)
    entry = git("ls-tree", "--full-tree", commit, "--", path).split(b"\t", 1)[0].split()
    if len(entry) < 2 or entry[1] != b"blob":
        return None
    return git("cat-file", "blob", f"{commit}:{path}")


def blobs(specs: list[str], raw: bool = False) -> dict[str, bytes | None]:
    """The bytes of each file *specs* names as `<commit>:<path>`, or None for one with no such file, read with one git
    process; each read as blob reads it (read_as: in the checkout's folder for a wiki path, unless *raw*), each result
    keyed by its spec as given."""
    if not specs:
        return {}
    read = []
    for spec in specs:
        commit, colon, path = spec.partition(":")
        read.append(f"{read_as(commit, path, raw)}:{path}" if colon else spec)
    output = git("cat-file", "--batch", data="".join(f"{spec}\n" for spec in read).encode())
    found: dict[str, bytes | None] = {}
    at = 0
    for spec in specs:
        end = output.index(b"\n", at)
        line, at = output[at:end], end + 1
        # `<spec> missing` for no such file, else `<object> <type> <size>` and the object's bytes.
        if line.endswith((b" missing", b" ambiguous")):
            found[spec] = None
            continue
        _, kind, size = line.rsplit(b" ", 2)
        found[spec] = output[at:at + int(size)] if kind == b"blob" else None
        at += int(size) + 1
    return found


def files_holding(commit: str, text: str, path: str) -> set[str]:
    """The files under *path* at *commit* (a commit or a tree, read in the checkout's folder: seen) that hold *text*,
    by their path from the repository's root."""
    result = subprocess.run(["git", "-C", str(wiki.ROOT), "grep", "-l", "-z", "-F", "-e", text, seen(commit), "--",
                             path],
                            capture_output=True, check=False)
    if result.returncode not in (0, 1):
        raise sync.GitError(result.stderr.decode("utf-8", "replace").strip() or "git grep failed")
    return {os.fsdecode(name).split(":", 1)[1] for name in result.stdout.split(b"\0") if name}


def tree_files(commit: str, *paths: str) -> set[str]:
    """Every file of *commit* (read in the checkout's folder: seen), or those under *paths*, by its path from the
    repository's root."""
    listing = git("ls-tree", "-r", "-z", "--name-only", "--full-tree", seen(commit), "--", *paths)
    return {os.fsdecode(path) for path in listing.split(b"\0") if path}


def own_folder(commit: str) -> str:
    """The wiki's folder of the commit *commit* itself, graph or blueprint (graph_folder.at); sync_wiki.GitError for one
    whose folder cannot be told, as for seen."""
    try:
        return graph_folder.at(commit, run=git)
    except graph_folder.FolderError as error:
        raise sync.GitError(str(error)) from None


#: What a run keeps of each commit it reads, named by its full id, by checkout and commit, the last few: make and verify
#: read the rows and the taxonomy of the same commits many times (kept).
_KEPT: dict[tuple[str, str], dict] = {}


def kept(commit: str) -> dict:
    """What the run keeps of the commit *commit*: its Git objects (fragments.Revision, under `revision`), which list
    each folder once, and what was read of them (link_rows, taxonomy_at). Kept for the last three commits named by
    their full id; nothing is kept for any other name, which may move. LayoutError for a commit git cannot read."""
    if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit):
        return {"revision": fragments.Revision(commit, wiki.ROOT)}
    key = (str(wiki.ROOT), commit)
    found = _KEPT.pop(key, None) or {"revision": fragments.Revision(commit, wiki.ROOT)}
    _KEPT[key] = found
    while len(_KEPT) > 3:
        del _KEPT[next(iter(_KEPT))]
    return found


@functools.cache
def legacy(commit: str) -> bool:
    """Whether the commit *commit*, named by its full id, holds the graph's data in the legacy layout, from before the
    cutover: its taxonomy in scripts/taxonomy.json (fragments.taxonomy_layout, from Git's objects alone). What a batch,
    a refresh or a trailing merge made on a state of main holds goes by its layout (see TAXONOMY_PATH). BatchError for
    a commit that holds the taxonomy in both layouts, or that git cannot read."""
    try:
        return fragments.taxonomy_layout(kept(commit)["revision"]) == "legacy"
    except fragments.LayoutError as error:
        raise BatchError(f"the graph's data at {commit} cannot be read: {error}") from None


def taxonomy_at(commit: str) -> dict:
    """The taxonomy of the commit *commit* as one dict, as scripts/taxonomy.json held it before the cutover: its core's
    keys and its placements by module (fragments.read_taxonomy), in either layout, read from Git's objects in the
    commit's own folder (own_folder); {} when it has none. Read once a run (kept), each call given a copy of its own.
    ValueError for a file that is no JSON, and BatchError for a commit that holds the taxonomy in both layouts."""
    try:
        read = kept(commit)
        if "taxonomy" not in read:
            read["taxonomy"] = fragments.read_taxonomy(read["revision"], own_folder(commit))
    except fragments.LayoutError as error:
        raise BatchError(f"the taxonomy of {commit} cannot be read: {error}") from None
    return marshal.loads(marshal.dumps(read["taxonomy"]))


def link_rows(commit: str) -> list[tuple[str, dict]]:
    """Every row of the links folder of the commit *commit*, in either layout, as the sync reads it
    (fragments.read_links): in the legacy form, its references relative to the links folder, each with its file by path
    from the repository's root in the checkout's folder (vault), as every path a commit gives is read (seen); read from
    Git's objects, in the commit's own folder (own_folder). Read once a run (kept) and shared, so that no caller may
    change them. A line or a file that holds no JSON object is left out: the sync stops on it itself. BatchError for a
    commit that holds the rows in both layouts."""
    try:
        read = kept(commit)
        key = ("rows", vault())
        if key not in read:
            links = fragments.read_links(read["revision"], own_folder(commit))
            read[key] = [(graph_folder.rebase(link.path, vault()), link.row) for link in links if link.row is not None]
    except fragments.LayoutError as error:
        raise BatchError(f"the rows of {commit} cannot be read: {error}") from None
    return read[key]


def relocated(old: str, new: str) -> bool:
    """Whether renaming *old* to *new* is the move of a library's folder under library/ (lakefile.toml's srcDir): from
    the library's folder at the top to its folder there, the rest of the path the same. A module keeps its name."""
    library, _, rest = old.partition("/")
    return library in wiki.LIBRARIES and bool(rest) and new == f"{wiki.source_folder(library)}/{rest}"


def changed_between(older: str, newer: str, relocations: bool = True) -> list[str]:
    """The files that differ between *older* and *newer*, both read in the checkout's folder (seen): the move from
    blueprint/ to graph/ changes none. Unless *relocations* is false, the move of the libraries' folders under
    library/ changes none either: a file it only relocates (relocated), its content the same, is no change to what
    the Lean holds. Any other rename is a change of both of its paths, and so is every rename without *relocations*,
    which a check of the files a commit may change takes."""
    if not relocations:
        return sorted(os.fsdecode(path) for path in git("diff", "--name-only", "--no-renames", "-z", seen(older),
                                                        seen(newer), "--").split(b"\0") if path)
    fields = [os.fsdecode(field) for field in git("diff", "--name-status", "--find-renames=100%", "-z", seen(older),
                                                  seen(newer), "--").split(b"\0")]
    changed: set[str] = set()
    at = 0
    while at < len(fields) and fields[at]:
        status = fields[at]
        if status[:1] in ("R", "C"):
            old, new = fields[at + 1], fields[at + 2]
            at += 3
            if not (status[:1] == "R" and relocated(old, new)):
                changed.update((old, new) if status[:1] == "R" else (new,))
        else:
            changed.add(fields[at + 1])
            at += 2
    return sorted(changed)


def batch_path(path: str, before: bool = False) -> bool:
    """Whether a batch may change *path*: a placement's file (PLACEMENT_FILE), or what the scoped sync writes, pages and
    folder pages, and rows' files (sync_wiki.written_by_sync); for a batch made before the cutover (*before*), the
    taxonomy, scripts/taxonomy.json, and links files (LEGACY_LINKS_FILE) instead, beside the pages and folder pages."""
    if before:
        return path == TAXONOMY_PATH or graph_folder.is_roadmap(path) or LEGACY_LINKS_FILE.fullmatch(path) is not None
    return PLACEMENT_FILE.fullmatch(path) is not None or sync.written_by_sync(path)


def library_module(path: str) -> str | None:
    """The module a Lean file of one of the five libraries is, as the taxonomy keys it, or None."""
    parts = wiki.module_parts(path) if path.endswith(".lean") else ()
    return "/".join(parts) if len(parts) > 1 and parts[0] in wiki.LIBRARIES else None


def trailer_block(message: str) -> list[str]:
    """The last paragraph of a commit message, after a blank line, when each of its lines is a `Key: value` trailer,
    as git reads a trailer block (trailer_lines), each line as stored, white space after it included; none otherwise."""
    lines = message.rstrip(GIT_SPACE).split("\n")
    blank = max((number for number, line in enumerate(lines) if not line.strip(GIT_SPACE)), default=None)
    block = lines[blank + 1:] if blank is not None else []
    return block if block and all(TRAILER_LINE.fullmatch(line.rstrip(GIT_SPACE)) for line in block) else []


def trailer_lines(message: str) -> list[str]:
    """The lines of a commit message's trailer block, the one place every batch trailer is read from (trailers,
    release_trailers, held_trailers): its last paragraph, after a blank line, when each of its lines is a `Key: value`
    trailer, as make writes it; none when the message has one paragraph or its last one holds anything else. Git reads
    that block alike (`git interpret-trailers --parse`, `%(trailers)`); a trailer-shaped line anywhere else in the
    message is prose to both. Lines and white space are git's, byte for byte: a line ends at a line feed only, and a
    blank line holds only GIT_SPACE, so a line of U+00A0 or U+3000 is text, which joins the paragraphs around it. Git
    may also read a last paragraph that mixes prose with trailers, when one of them is a trailer git itself writes,
    such as `Signed-off-by:`: here such a paragraph holds no trailer, so a batch whose trailers it holds is no batch,
    and verify refuses it. Pure, and so free of the runner's `trailer.*` and `core.commentChar` settings, which git's
    own parser follows.

    Git reads a trailer's key in any case: `graph-sync-held:` is a hold to it. A block with a `Graph-sync-` key in any
    case that is not one of the batch's own keys, spelt as make spells it (BATCH_TRAILERS), a variant spelling or a
    key make never writes, holds no trailer either, so that no reader takes a hold or a release that git reads for one
    it ignores."""
    block = [line.rstrip(GIT_SPACE) for line in trailer_block(message)]
    if not block:
        return []
    keys = [line.partition(":")[0] for line in block]
    if any(key.lower().startswith(TRAILER_FAMILY) and key not in BATCH_TRAILERS for key in keys):
        return []
    return block


def trailers(message: str) -> dict[str, str]:
    """The batch trailers a commit message's trailer block (trailer_lines) gives, each once, or {} when one is missing
    or given twice."""
    found: dict[str, list[str]] = {}
    for line in trailer_lines(message):
        if match := TRAILER.fullmatch(line):
            found.setdefault(match.group(1), []).append(match.group(2))
    if set(found) != {BASE_TRAILER, THROUGH_TRAILER} or any(len(values) != 1 for values in found.values()):
        return {}
    return {key: values[0] for key, values in found.items()}


def batch_of(commit: str, head: str) -> tuple[str, str] | None:
    """(base, through) when *commit* is a batch for the `main` whose tip is *head*: one commit, whose message make
    wrote (SUBJECT, then the two trailers), on the commit its `Graph-sync-through:` trailer names, with a
    `Graph-sync-base:` trailer naming an older commit, both of them on *head*'s first-parent history (mainline), that
    changes a batch's files and nothing else, as the layout of the commit it was made on has them (batch_path,
    legacy), but for the retired baseline (RETIRED_PATH)."""
    parents = git("rev-list", "--parents", "-n", "1", commit).decode().split()[1:]
    message = git("log", "-1", "--format=%B", commit).decode("utf-8", "replace")
    found = trailers(message)
    if len(parents) != 1 or not found or parents[0] != found[THROUGH_TRAILER]:
        return None
    base, through = found[BASE_TRAILER], found[THROUGH_TRAILER]
    if message.split("\n", 1)[0] != f"{SUBJECT}{through[:12]}":
        return None
    if base not in mainline(head) or through not in mainline(head) or not is_ancestor(base, through):
        return None
    # Every path the commit changes, a file it only moves included (relocations=False).
    changed = changed_between(through, commit, relocations=False)
    before = bool(changed) and legacy(through)
    if not changed or not all(batch_path(path, before) or path == RETIRED_PATH and holds_retired(through, commit)
                              and before_retirement(through) for path in changed):
        return None
    return base, through


def refresh_subject(commit: str, onto: str) -> str:
    """The first line of the message of a refresh (run_refresh) of the batch *commit* with the commit of main *onto*."""
    return f"{REFRESH_SUBJECT}{commit[:12]} with main at {onto[:12]}"


def commit_message(commit: str) -> str:
    """The message of *commit*, every byte of it as git stores it: what follows the blank line that ends its header."""
    return git("cat-file", "commit", commit).partition(b"\n\n")[2].decode("utf-8", "replace")


def refresh_claim(commit: str) -> str | None:
    """The first line of *commit*'s message, as it is stored, up to its first line feed, when that line is a refresh's
    whole subject (REFRESH_ENVELOPE), which makes *commit* a refresh's claim; None otherwise. The one test of a claim,
    for refresh_links and merged_batch, so for base, make, verify and refresh alike. Not git's `%s`, which joins the
    lines of a message's first paragraph: a subject split over two lines claims nothing, and a claim followed by
    another line is still one."""
    line = commit_message(commit).split("\n", 1)[0]
    return line if REFRESH_ENVELOPE.fullmatch(line) else None


def refresh_links(commit: str, head: str) -> tuple[str, str, str, list[tuple[str, str]]] | None:
    """(the batch, its base, the commit it was made on, and each refresh, the oldest first, with the commit of main it
    merges) when *commit* is a refresh of a batch for the `main` whose tip is *head*: a merge commit whose first line is
    a refresh's (refresh_claim), whose first parent is the batch (batch_of) or a refresh of it, and whose second is a
    commit of *head*'s first-parent history (mainline) after the one the first parent stands on, the batch's
    `Graph-sync-through:` commit or the commit of main the refresh before merges; None otherwise. The trees and the
    messages are check_refresh's to compare."""
    chain: list[tuple[str, str, str]] = []
    at = commit
    while (subject := refresh_claim(at)) is not None:
        parents = git("rev-list", "--parents", "-n", "1", at).decode().split()[1:]
        if len(parents) != 2:
            break
        chain.append((at, parents[1], subject))
        at = parents[0]
    if not chain or (found := batch_of(at, head)) is None:
        return None
    start = found[1]
    for link, onto, subject in reversed(chain):
        if (subject != refresh_subject(at, onto) or onto not in mainline(head) or onto == start
                or not is_ancestor(start, onto)):
            return None
        start = onto
    return at, *found, [(link, onto) for link, onto, _ in reversed(chain)]


@functools.cache
def refresh_problem(commit: str, through: str, chain: tuple[tuple[str, str], ...], legacy: bool = False) -> str | None:
    """Why check_refresh refuses the refreshes *chain* of the batch *commit*, made on *through*, as legacy refreshes
    when *legacy*, or None when it takes them, without the advice check_refresh gives the pull request's author: checked
    once a process for each chain, as each check merges whole trees. A failure of git itself is the runner's, never the
    chain's: RunnerError."""
    try:
        check_refresh(commit, through, list(chain), legacy)
    except RunnerError:
        raise
    except BatchError as error:
        return error.why
    except (sync.GitError, subprocess.CalledProcessError) as error:
        raise RunnerError(f"git failed while the tool re-checked the refresh {chain[-1][0]}, which says nothing of it: "
                          f"{error}") from None
    return None


def trail_subject(commit: str, onto: str) -> str:
    """The first line of the message of a trailing merge of the commit of main *onto* into the batch *commit*'s pull
    request."""
    return f"{TRAIL_SUBJECT}{onto[:12]} into the graph-sync batch {commit[:12]}"


def trail_claim(commit: str) -> str | None:
    """The first line of *commit*'s message, as it is stored, up to its first line feed, when that line is a trailing
    merge's whole subject (TRAIL_ENVELOPE), which makes *commit* a trailing merge's claim; None otherwise: the one test
    of such a claim, for trail_links and merged_batch, read as refresh_claim reads a refresh's."""
    line = commit_message(commit).split("\n", 1)[0]
    return line if TRAIL_ENVELOPE.fullmatch(line) else None


def batch_claim(commit: str) -> list[str]:
    """The lines of *commit*'s trailer block, as git reads one (trailer_block), whose key starts as a batch's do,
    `Graph-sync-` in any case (TRAILER_FAMILY), each as stored: a message that carries any claims a batch, which a
    merged head may only be as a batch, a refresh of one or a trailing merge of one (merged_batch); none otherwise.
    A trailing merge carries the batch's, byte for byte (check_trail)."""
    return [line for line in trailer_block(commit_message(commit)) if line.lower().startswith(TRAILER_FAMILY)]


def trail_links(commit: str, head: str) -> tuple[str, str, str, list[tuple[str, str]]] | None:
    """(the batch, its base, the commit it was made on, and each trailing merge, the oldest first, with the commit of
    main it merges) when *commit* is a trailing merge of a batch for the `main` whose tip is *head*: a merge commit of
    two parents whose first line is a trailing merge's (trail_claim), whose first parent is the batch (batch_of) or a
    trailing merge of it, never a refresh, and whose second is a commit of *head*'s first-parent history (mainline)
    after the one the first parent stands on, the batch's `Graph-sync-through:` commit or the one the trailing merge
    before merges, with the subject that names it and the batch (trail_subject); None otherwise. The trees and the
    messages are check_trail's to compare."""
    chain: list[tuple[str, str, str]] = []
    at = commit
    while (subject := trail_claim(at)) is not None:
        parents = git("rev-list", "--parents", "-n", "1", at).decode().split()[1:]
        if len(parents) != 2:
            break
        chain.append((at, parents[1], subject))
        at = parents[0]
    if not chain or (found := batch_of(at, head)) is None:
        return None
    start = found[1]
    for link, onto, subject in reversed(chain):
        if (subject != trail_subject(at, onto) or onto not in mainline(head) or onto == start
                or not is_ancestor(start, onto)):
            return None
        start = onto
    return at, *found, [(link, onto) for link, onto, _ in reversed(chain)]


@functools.cache
def trail_problem(commit: str, chain: tuple[tuple[str, str], ...]) -> str | None:
    """Why check_trail refuses the trailing merges *chain* of the batch *commit*, or None when it takes them: checked
    once a process for each chain, as refresh_problem checks a refresh's. A failure of git itself is the runner's, never
    the chain's: RunnerError."""
    try:
        check_trail(commit, list(chain))
    except RunnerError:
        raise
    except BatchError as error:
        return error.why
    except (sync.GitError, subprocess.CalledProcessError) as error:
        raise RunnerError(f"git failed while the tool re-checked the trailing merge {chain[-1][0]}, which says nothing "
                          f"of it: {error}") from None
    return None


@functools.cache
def merge_commits(head: str) -> dict[str, str]:
    """The merge of *head*'s first-parent history that merged each pull request's head (merged_heads), by head."""
    lines = git("rev-list", "--first-parent", "--merges", "--parents", head).decode().splitlines()
    return {parts[2]: parts[0] for parts in (line.split() for line in lines) if len(parts) > 2}


@functools.cache
def resolved_merges(head: str, kind: str = "merge") -> dict[str, str]:
    """The merges of *head*'s first-parent history that base, make and verify pass over though their pull request's head
    is a refresh's or a trailing merge's claim that fails its re-check (merged_batch), each with why it is resolved: the
    list scripts/graph-batch-resolved.txt holds at *head*, a code-owned file that changes only in a reviewed pull
    request. Its lines are blank, comments (`#`), or a merge's full commit name, one space and a reason; or, with *kind*
    `legacy-refresh`, the merges its `legacy-refresh` lines name, whose refreshes merged_batch re-checks as legacy
    refreshes (RETIRED_PATH). BatchError, naming the line, for any other line, a merge listed twice, or one that is no
    merge of *head*'s first-parent history (it may not name a pull request's own commit, say); no file lists nothing."""
    data = blob(head, RESOLVED_PATH)
    if data is None:
        return {}
    merges = set(merge_commits(head).values())
    listed = resolved_lines(data, f"at {head}", kind)
    for merge, (number, _) in listed.items():
        if merge not in merges:
            raise BatchError(f"{RESOLVED_PATH}, line {number}, at {head}, lists {merge}, which is no merge of main's "
                             "first-parent history: fix it in a reviewed pull request")
    return {merge: reason for merge, (_, reason) in listed.items()}


def resolved_lines(data: bytes, where: str, kind: str = "merge") -> dict[str, tuple[int, str]]:
    """The lines of one *kind* (RESOLVED_LINES) scripts/graph-batch-resolved.txt *data* holds, each by what it names,
    with its line and reason, in their order: the merges it lists, the commits it records as `synced`, the numbers of
    the pull requests it withholds (`withhold-pr`) or the merges of legacy refreshes (`legacy-refresh`), the shape
    resolved_merges, synced_points and withheld_pulls check, which a test applies to the committed file. BatchError,
    naming the line and *where* the file is, unless it is UTF-8 and each line is blank, a comment (`#`), or a line of
    one of those kinds, a merge's or a commit's full name or a pull request's number, one space and a reason, nothing
    named twice in one kind."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise BatchError(f"{RESOLVED_PATH} {where} is not UTF-8: fix it in a reviewed pull request") from None
    found: dict[tuple[bool, str], tuple[int, str]] = {}
    for number, line in enumerate(text.split("\n"), 1):
        if not line.strip() or line.startswith("#"):
            continue
        matches = [(name, match) for name, pattern in RESOLVED_LINES.items() if (match := pattern.fullmatch(line))]
        if not matches:
            problem = ("is not a merge's full commit name, `synced` and a commit's, `withhold-pr` and a pull "
                       "request's number or `legacy-refresh` and a merge's, one space and a reason")
        elif (key := (matches[0][0], (match := matches[0][1]).group(1))) in found:
            problem = f"lists {match.group(1)} again"
        else:
            found[key] = (number, match.group(2))
            continue
        raise BatchError(f"{RESOLVED_PATH}, line {number}, {where}, {problem}: fix it in a reviewed pull request")
    return {name: line for (named, name), line in found.items() if named == kind}


def synced_points(head: str) -> dict[str, str]:
    """The states of *head*'s first-parent history the graph was synced through outside a batch, as a cut's sync run
    syncs it with no `Graph-sync-through:` trailer, each with why: the `synced` lines of the list
    scripts/graph-batch-resolved.txt holds at *head* (resolved_lines), the main being checked, read from the checkout
    the tool runs in, which must be a clean checkout of upstream main, as for resolved_merges. BatchError for one that
    is no commit of *head*'s first-parent history; no file records none."""
    data = blob(head, RESOLVED_PATH)
    if data is None:
        return {}
    listed, states = resolved_lines(data, f"at {head}", "synced"), mainline(head)
    for commit, (number, _) in listed.items():
        if commit not in states:
            raise BatchError(f"{RESOLVED_PATH}, line {number}, at {head}, records {commit} as synced, which is no "
                             "commit of main's first-parent history: fix it in a reviewed pull request")
    return {commit: reason for commit, (_, reason) in listed.items()}


def withheld_pulls(head: str) -> dict[int, str]:
    """The merged pull requests whose descriptions a batch applies no `Place:` or `Graph:` line of, such as one whose
    change a later commit reverts, each with why: the `withhold-pr` lines of the list scripts/graph-batch-resolved.txt
    holds at *head* (resolved_lines), the main being checked, as make and verify read it (bodies_for)."""
    data = blob(head, RESOLVED_PATH)
    return {int(number): why for number, (_, why) in resolved_lines(data, f"at {head}", "withhold-pr").items()} \
        if data is not None else {}


def next_start(head: str, last: tuple[str, str, str] | None, checked: str | None = None) -> tuple[str, str] | None:
    """Where the next batch on *head* starts, and why: the `Graph-sync-through:` commit of *last*, the last batch
    (last_batch), or the newest state of *head*'s first-parent history that the list of *checked* (*head* by default)
    records as synced (synced_points), whichever is newer; None for neither."""
    order = {commit: at for at, commit in enumerate(git("rev-list", "--first-parent", head).decode().split())}
    ends = [(commit, f"which {RESOLVED_PATH} records as synced") for commit in synced_points(checked or head)
            if commit in order] + ([(last[2], "where the last batch ended")] if last else [])
    return min(ends, key=lambda end: order.get(end[0], len(order))) if ends else None


def batch_range(commit: str, head: str) -> tuple[str, str] | None:
    """(base, through) of the batch *commit* is (batch_of), or of the batch it refreshes (refresh_links) or trails
    (trail_links), as their commits say, with no re-check of a refresh's or a trailing merge's trees; None for any
    other commit."""
    if found := batch_of(commit, head):
        return found
    if refreshed := refresh_links(commit, head):
        return refreshed[1], refreshed[2]
    return (trailed[1], trailed[2]) if (trailed := trail_links(commit, head)) else None


def merged_batch(commit: str, head: str, strict: bool = True,
                 checked: str | None = None) -> tuple[str, str, str] | None:
    """(the batch, its base, the commit it brought the graph up to) when *commit*, the head of a merged pull request, is
    a batch (batch_of), a refresh of one whose trees are exactly what refresh writes (refresh_links, check_refresh), or
    were, for a legacy refresh whose merge a `legacy-refresh` line of the list of *checked* names (legacy_problem),
    which merges the batch as it is, or a trailing merge of a batch that, with each trailing merge below it, merges main
    as git merges it, each file git cannot merge resolved as the three-way merge of its two sides from their merge base
    (trail_links, check_trail); None when it is none of them and its first line is not a refresh's (refresh_claim) or a
    trailing merge's (trail_claim) and its message carries no batch trailer (batch_claim), as for an ordinary pull
    request. BatchError, naming the merge, for a merged head whose first line is a refresh's but which is no refresh of
    a batch of main, or a trailing merge's but which is no trailing merge of one, or whose message carries a batch
    trailer but which is none of the three, or whose re-check fails, its message included: no batch can then tell where
    the last one ended, so base, make and verify stop (they fail closed). None for it instead when its merge is listed
    as resolved (resolved_merges) in the list of *checked*, the main being checked (*head* by default), whatever part of
    its history *head* is, or when not *strict*, for a caller that only counts batches (merged_batches)."""
    if found := batch_of(commit, head):
        return commit, *found
    claim, merge, advice = "a refresh's", merge_commits(head).get(commit, "a merge of main"), None
    if trail_claim(commit) is not None:
        claim = "a trailing merge's"
        if (trailed := trail_links(commit, head)) is None:
            problem = ("it is no trailing merge of a batch of main: a merge whose first parent is the batch or a "
                       "trailing merge of it, whose second is a later commit of main's first-parent history than the "
                       "one the first parent stands on, with the subject that names it and the batch")
        else:
            batch, base, through, chain = trailed
            if (problem := trail_problem(batch, tuple(chain))) is None:
                return batch, base, through
    elif refresh_claim(commit) is None:
        if not batch_claim(commit):
            return None
        claim, problem = "a batch's", (
            "it carries Graph-sync trailers, but it is neither a batch of main, one commit with make's message and its "
            f"{BASE_TRAILER} and {THROUGH_TRAILER} trailers, on the commit the second names, both commits on main's "
            "first-parent history, that changes only a batch's files, nor a refresh of one, nor a trailing merge of "
            "one")
    elif (refreshed := refresh_links(commit, head)) is None:
        problem = ("it is no refresh of a batch of main: a merge whose first parent is the batch or a refresh of it, "
                   "whose second is a later commit of main's first-parent history, with the subject that names both")
    else:
        batch, base, through, chain = refreshed
        legacy = merge in resolved_merges(checked or head, "legacy-refresh")
        if (problem := refresh_problem(batch, through, tuple(chain), legacy)) is None:
            return batch, base, through
        if not legacy and legacy_problem(batch, through, tuple(chain)) is None:
            advice = (f"if it is a refresh written before main dropped {RETIRED_PATH}, add the line `legacy-refresh "
                      f"{merge} <why>` to {RESOLVED_PATH} in a reviewed pull request, which re-checks it as one")
    if not strict or merge in resolved_merges(checked or head):
        return None
    raise BatchError(f"{merge} merged {commit}, whose message is {claim}, but its re-check fails: {problem}. Until "
                     "that merge is resolved, no batch can tell where the last one ended: " + (
                         advice or f"if it is understood, add {merge}, a space and the reason to {RESOLVED_PATH} in a "
                         "reviewed pull request"))


@functools.cache
def merged_heads(head: str) -> frozenset[str]:
    """The heads of the pull requests merged into *head*'s first-parent history, which their reviews covered: the
    second parents of its merges, not the commits within a merged branch."""
    return frozenset(merge_commits(head))


@functools.cache
def batch_candidates(head: str) -> tuple[str, ...]:
    """The commits of *head*'s history whose message holds a batch trailer's key (`Graph-sync-`, in any case), a
    refresh's subject or a trailing merge's anywhere, in topological order, the newest first: a superset of the batches
    and of the claims of a batch, a refresh and a trailing merge, which merged_batch tells apart."""
    listing = git("log", "--topo-order", "--format=%H", "--fixed-strings", "--regexp-ignore-case",
                  f"--grep={TRAILER_FAMILY}", f"--grep={REFRESH_SUBJECT}", f"--grep={TRAIL_SUBJECT}", head)
    return tuple(listing.decode().split())


@functools.cache
def merged_after(head: str, since: str) -> frozenset[str]:
    """The heads of the pull requests that the merges of *head*'s first-parent history after its commit *since*
    merged."""
    lines = git("rev-list", "--first-parent", "--merges", "--parents", head, f"^{since}").decode().splitlines()
    return frozenset(parts[2] for parts in (line.split() for line in lines) if len(parts) > 2)


def batch_heads(head: str, since: str | None = None) -> list[str]:
    """The heads of the pull requests merged into *head*'s first-parent history (merged_heads), by a merge after its
    commit *since* if given, that may be batches, refresh claims or trailing merge claims (batch_candidates), the
    newest first: those last_batch reads, and those last_batch and verify re-check (merged_batch)."""
    merged = merged_heads(head) if since is None else merged_after(head, since)
    return [commit for commit in batch_candidates(head) if commit in merged]


def last_batch(head: str, checked: str | None = None) -> tuple[str, str, str] | None:
    """The newest batch merged into *head*, as (its commit, its base, the commit it brought the graph up to): the head
    of a merged pull request (batch_heads) that is a batch, a refresh of one or a trailing merge of one
    (merged_batch, which fails closed on a merged refresh or trailing merge that its re-check refuses). Each batch is
    made on a main that holds the one before, and a refresh or a trailing merge is a descendant of its batch, so the
    first in topological order is the newest. Before it returns the batch, every head merged after the batch's
    `Graph-sync-through:` commit is re-checked too, those merged before the batch itself included, which the walk stops
    short of: one that fails closed stops base and make as it stops verify. The list of resolved merges is that of
    *checked*, the main being checked (*head* by default; verify passes its main when it reads the batches before the
    one it checks), read first, so a malformed one stops them too (resolved_merges)."""
    checked = checked or head
    resolved_merges(checked)
    resolved_merges(checked, "legacy-refresh")
    for commit in batch_heads(head):
        if found := merged_batch(commit, head, checked=checked):
            for later in batch_heads(head, found[2]):
                merged_batch(later, head, checked=checked)
            return found
    return None


def merged_pull_requests(base: str, head: str) -> list[tuple[int, str]]:
    """The pull requests the merge queue merged into main after *base*, up to *head*, oldest first: each with its merge
    commit on main's first-parent history. With a merged-PR list (use_merged), also the pull requests it lists in that
    range, each with its commit, whose own change is the commit's change from its first parent: the list's, in its
    order, after the merges it does not list, which are older than its own range."""
    found = []
    for line in git("log", "--first-parent", "--reverse", "--format=%H %s", f"{base}..{head}").decode().splitlines():
        commit, _, subject = line.partition(" ")
        if match := MERGE.match(subject):
            found.append((int(match.group(1)), commit))
    if MERGED is not None:
        inside = range_commits(base, head)
        if listed := [(number, commit) for number, commit in MERGED.merged if commit in inside]:
            known = {commit for _, commit in listed}
            found = [(number, commit) for number, commit in found if commit not in known] + listed
    return found


@functools.cache
def merged_numbers(head: str) -> frozenset[int]:
    """The numbers of the pull requests the merge queue merged into *head*'s first-parent history, and of those a
    merged-PR list names (use_merged)."""
    subjects = git("log", "--first-parent", "--merges", "--format=%s", head).decode("utf-8", "replace").splitlines()
    listed = {number for number, _ in MERGED.merged} if MERGED is not None else set()
    return frozenset(int(match.group(1)) for subject in subjects if (match := MERGE.match(subject))) | listed


@functools.cache
def range_commits(base: str, head: str) -> frozenset[str]:
    """The commits of *head*'s history that are not in *base*'s."""
    return frozenset(git("rev-list", f"{base}..{head}").decode().split())


@dataclass(frozen=True)
class MergedList:
    """A merged-PR list that read_merged checked (--merged): the main it was made for and the pull requests merged after
    the batch's base up to *head*, oldest first, each as its number and its commit."""
    head: str
    merged: tuple[tuple[int, str], ...]


# The merged-PR list make or verify reads (use_merged), which merged_pull_requests and merged_numbers add to theirs;
# None without --merged.
MERGED: MergedList | None = None


def read_merged(path: Path, base: str, head: str) -> MergedList:
    """The merged-PR list *path* gives for a batch from *base* up to *head* (--merged): JSON {"schema": MERGED_SCHEMA,
    "head": "<head>", "merged": [{"number": N, "commit": "<commit>", "kind": "merge" | "fix-merge" | "squash" |
    "fix-squash"}, ...]}, oldest first, for a main whose first-parent history merges pull requests in other ways than
    the merge queue's own merges, which merged_pull_requests reads: as squashes, or within merges of integrated trees.
    It adds pull requests to those merged_pull_requests finds, and is exactly what scripts/landing/merged_list.py writes: git's
    own entries for the range (merged_list.merged_entries). BatchError, saying why, unless it is that JSON, with no
    other member, for *head* itself, and:
    - every commit it lists is in *head*'s history and not in *base*'s;
    - no commit is listed twice; a number may be, for a pull request merged twice, as main's first-parent history may
      merge one, which merged_pull_requests then gives twice too;
    - each `merge` and `fix-merge` is a commit of two or more parents whose first line is the merge queue's for its
      number (MERGE); a `fix-merge`'s second parent is a review fix, a commit of one parent, the pull request's head,
      whose message starts as REVIEW_FIX says, so that the merge's change from its first parent is the pull request's
      with the fix; and each `squash` or `fix-squash` is a commit of one parent whose first line is a squash's for its
      number (SQUASH), or the merge queue's merge's, as a pull request landed in one commit;
    - every commit after *base* on *head*'s first-parent history whose first line is the merge queue's for a number
      (merged_pull_requests) is listed, with that number;
    - it lists every entry git's history gives (merged_list.merged_entries: the first-parent history's merges and
      squashes, and those on the line of trees each merge of integrated trees there merges), with its number and its
      kind, a `fix-squash` standing for a squash, as git cannot tell the two apart, and no other commit; a merge of
      main back into a tree's line (its other parents all on the outer merge's first parent's history) gives nothing,
      a landing onto an older main, cut and carried (two parents, the first one of main's states), gives its own second
      parent's line, as in merged_list, a merge of two parents that brings no pull request's merge or squash gives
      nothing, and any other merge of trees within another, or of more than two parents on the first-parent history,
      stops the check;
    - no commit it lists is an ancestor of one it lists before it."""
    try:
        data = fragments.strict_loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise BatchError(f"--merged {path} cannot be read ({error})") from None

    def refuse(why: str) -> BatchError:
        return BatchError(f"--merged {path} {why}")

    if (not isinstance(data, dict) or set(data) != {"schema", "head", "merged"} or data["schema"] != MERGED_SCHEMA
            or not isinstance(data["merged"], list)):
        raise refuse(f'is not a merged-PR list: one object of "schema": "{MERGED_SCHEMA}", "head" and "merged"')
    if data["head"] != head:
        raise refuse(f"is made for {data['head']}, not for {head}, the commit the batch is made on")
    entries = []
    for entry in data["merged"]:
        if (not isinstance(entry, dict) or set(entry) != {"number", "commit", "kind"}
                or type(entry["number"]) is not int
                or entry["number"] < 1 or not isinstance(entry["commit"], str)
                or not re.fullmatch(r"[0-9a-f]{40}", entry["commit"]) or entry["kind"] not in MERGED_KINDS):
            raise refuse(f"has an entry that is not {{\"number\": N, \"commit\": \"<full commit name>\", \"kind\": "
                         f"{' | '.join(sorted(MERGED_KINDS))}}}: {json.dumps(entry)[:200]}")
        entries.append((entry["number"], entry["commit"], entry["kind"]))
    if repeated := sorted(key for key, count in Counter(commit for _, commit, _ in entries).items() if count > 1):
        raise refuse(f"lists the commit {', '.join(repeated[:10])} more than once")
    # One walk of the range, with each commit's parents, answers the rest.
    parents = {line.split()[0]: line.split()[1:]
               for line in git("rev-list", "--parents", f"{base}..{head}").decode().splitlines()}
    if outside := [commit for _, commit, _ in entries if commit not in parents]:
        raise refuse(f"lists {', '.join(outside[:10])}, not in {head}'s history after {base}")
    listed = {commit: (number, kind) for number, commit, kind in entries}
    subjects = {}
    if entries:
        lines = git("log", "--no-walk=unsorted", "--format=%H %s", "--stdin",
                    data="".join(f"{commit}\n" for commit in listed).encode()).decode("utf-8", "replace").splitlines()
        subjects = dict(line.partition(" ")[::2] for line in lines)
    # The parents and the message of each fix-merge's second parent, which need not be in the range.
    fixes: dict[str, tuple[int, str]] = {}
    if seconds := sorted({parents[commit][1] for _, commit, kind in entries
                          if kind == "fix-merge" and len(parents[commit]) > 1}):
        records = git("log", "--no-walk=unsorted", "--format=%H%x00%P%x00%B%x00", "--stdin",
                      data="".join(f"{commit}\n" for commit in seconds).encode()).decode("utf-8", "replace")
        fields = records.split("\0")
        fixes = {fields[at].strip(): (len(fields[at + 1].split()), fields[at + 2])
                 for at in range(0, len(fields) - 2, 3)}
    for number, commit, kind in entries:
        match = MERGE.match(subjects.get(commit, ""))
        if kind in ("merge", "fix-merge") and (len(parents[commit]) < 2 or not match or int(match.group(1)) != number):
            raise refuse(f"lists {commit} as the {kind} of #{number}, which it is not: a merge's first line is "
                         f"`Merge pull request #{number} from …` and it has two parents or more")
        if kind == "fix-merge":
            second = parents[commit][1]
            fix_parents, message = fixes.get(second, (0, ""))
            if fix_parents != 1 or not message.startswith(REVIEW_FIX):
                raise refuse(f"lists {commit} as the fix-merge of #{number}, but its second parent {second} is no "
                             f"review fix: a commit of one parent whose message starts `{REVIEW_FIX}`")
        if kind in ("squash", "fix-squash") and len(parents[commit]) != 1:
            raise refuse(f"lists {commit} as a {kind} of #{number}, which has {len(parents[commit])} parents, not one")
        if kind in ("squash", "fix-squash") and not ((claim := SQUASH.match(subjects.get(commit, "")) or match)
                                                     and int(claim.group(1)) == number):
            raise refuse(f"lists {commit} as a {kind} of #{number}, which it is not: a squash's first line is "
                         f"`Squashes #{number} at <commit>`, or `Merge pull request #{number} from …`")
    for number, commit in merged_pull_requests(base, head):
        if commit not in listed:
            raise refuse(f"leaves out {commit}, which merged #{number} on {head}'s first-parent history")
        if listed[commit][0] != number:
            raise refuse(f"lists {commit} as #{listed[commit][0]}, but it merged #{number}")
    # Git's own entries, by the walk merged_list.py prints.
    try:
        found = listing.merged_entries(base, head, run=git_text)
    except listing.NestedTree as error:
        raise refuse(f"cannot be checked: {error}") from None
    for number, commit, kind, trees in found:
        where = (f"on the line of trees that {trees} merges on {head}'s first-parent history" if trees
                 else f"on {head}'s first-parent history")
        if commit not in listed:
            raise refuse(f"leaves out {commit}, the {kind} of #{number} {where}")
        given, called = listed[commit]
        if given != number or called != kind and (called, kind) != ("fix-squash", "squash"):
            raise refuse(f"lists {commit} as the {called} of #{given}, but it is the {kind} of #{number} {where}")
    if stray := sorted(listed.keys() - {commit for _, commit, _, _ in found}):
        raise refuse(f"lists {', '.join(stray[:10])}, which git's history after {base} up to {head} gives as no pull "
                     "request's merge or squash: the list is what scripts/landing/merged_list.py writes, no more")
    # Each commit's listed ancestors in the range, as bits of their places in the list, oldest commit first.
    place = {commit: index for index, (_, commit, _) in enumerate(entries)}
    reach: dict[str, int] = {}
    for commit in reversed(git("rev-list", "--topo-order", f"{base}..{head}").decode().split()):
        bits = 1 << place[commit] if commit in place else 0
        for parent in parents[commit]:
            bits |= reach.get(parent, 0)
        reach[commit] = bits
    for index, (_, commit, _) in enumerate(entries):
        if later := reach[commit] >> (index + 1):
            ancestor = entries[index + 1 + (later & -later).bit_length() - 1][1]
            raise refuse(f"lists {ancestor} after {commit}, which it is an ancestor of: the list is oldest first")
    return MergedList(head, tuple((number, commit) for number, commit, _ in entries))


def use_merged(path: Path | None, base: str, head: str, bodies: Path | None = None) -> None:
    """Check the merged-PR list *path* for a batch from *base* up to *head* (read_merged), if given, and make it the
    one merged_pull_requests and merged_numbers add to theirs, for the rest of the run. BatchError for a list given
    without the descriptions file *bodies* (--bodies): gh finds no description for a pull request that main merged
    otherwise than with the merge queue's merge, and would read a description that the file withholds."""
    global MERGED
    if path is not None:
        if bodies is None:
            raise BatchError("--merged needs --bodies: with a merged-PR list, every description comes from the "
                             "descriptions file, as gh finds none for a pull request main merged otherwise than with "
                             "the merge queue's merge, and would read one the file withholds")
        MERGED = read_merged(path, base, head)
        merged_numbers.cache_clear()


def merged_bodies(path: Path | None, bodies: dict[int, str], base: str, head: str) -> None:
    """With a merged-PR list (use_merged), BatchError, naming the pull requests, unless the descriptions file *path*
    gives *bodies* an entry for every pull request merged after *base* up to *head* (merged_pull_requests), and every
    entry it does not withhold (read_bodies) its rendering: a string, empty only for an empty description. Nothing
    without a list."""
    if MERGED is None:
        return
    if missing := sorted({number for number, _ in merged_pull_requests(base, head)} - bodies.keys()):
        raise BatchError(f"--bodies {path} has no entry for {numbered(missing)}, merged after {base} up to {head}: "
                         "with --merged, every pull request merged in the batch's range has one")
    if bare := sorted(number for number, text in bodies.items() if not getattr(text, "withheld", False)
                      and (getattr(text, "html", None) is None or (text and not text.html))):
        raise BatchError(f"--bodies {path} gives {numbered(bare)} no rendering: with --merged, every description the "
                         'file does not withhold comes with its "html", empty only for an empty description')


@functools.cache
def merged_batches(head: str, after: str | None = None) -> tuple[tuple[int, str, str, str], ...]:
    """The batches merged into *head*'s first-parent history, oldest first, each as the number of the pull request that
    merged it, its commit, its base and the commit it brought the graph up to: the heads of merged pull requests that
    are batches, refreshes of one or trailing merges of one (merged_batch), as last_batch finds the newest. With
    *after*, only those merged after it whose range reaches past it, as its commits say (batch_range): no older refresh
    or claim is re-checked, so the cost does not grow with every batch ever refreshed. It counts batches for a
    description, and stops on no claim: that is last_batch's and verify's to do, over the heads merged after the last
    batch's `Graph-sync-through:` commit, which make and verify read first, so a claim that fails its re-check is left
    out here."""
    merges = {}
    lines = git("log", "--first-parent", "--merges", "--format=%P%x09%s", head).decode("utf-8", "replace").splitlines()
    for line in lines:
        parents, _, subject = line.partition("\t")
        if len(parts := parents.split()) > 1 and (match := MERGE.match(subject)):
            merges[parts[1]] = int(match.group(1))
    found = []
    for commit in batch_candidates(head):
        if commit not in merges or after is not None and commit not in merged_after(head, after):
            continue
        if after is not None and (span := batch_range(commit, head)) and (span[1] == after
                                                                         or not is_ancestor(after, span[1])):
            continue
        if trail := merged_batch(commit, head, strict=False):
            found.append((merges[commit], *trail))
    return tuple(reversed(found))


class Body(str):
    """A merged pull request's description; whether it was edited after the merge (*edited*), when its `Place:` lines
    are left out, as no review of the merge saw them; GitHub's rendering of it (*html*), when known, of which only
    the lines it shows as plain text count (visible_lines); and whether the descriptions file withholds it
    (*withheld*, read_bodies), when it is empty and its `Place:` and `Graph:` lines count for nothing."""
    edited: bool = False
    html: str | None = None
    withheld: bool = False
    why: str = "its description is withheld"


def body(text: str, edited: bool = False, rendered: str | None = None, withheld: bool = False) -> Body:
    value = Body(text)
    value.edited, value.html, value.withheld = edited, rendered, withheld
    return value


def fetch_bodies(merged: list[tuple[int, str]]) -> dict[int, Body]:
    """The descriptions of the pull requests *merged*, read with `gh api graphql`, forty at a time, each marked when it
    was edited after the merge; one whose merge commit is not the one main has is left out."""
    bodies: dict[int, Body] = {}
    owner, name = REPOSITORY.split("/")
    for start in range(0, len(merged), 40):
        chunk = merged[start:start + 40]
        fields = " ".join(f"p{number}: pullRequest(number: {number}) {{ number body bodyHTML mergedAt lastEditedAt "
                          "mergeCommit { oid } }" for number, _ in chunk)
        query = f'query {{ repository(owner: "{owner}", name: "{name}") {{ {fields} }} }}'
        try:
            result = subprocess.run(["gh", "api", "graphql", "-f", f"query={query}"], capture_output=True, text=True)
        except FileNotFoundError:
            raise BatchError("reading the pull requests' descriptions needs `gh`, logged in; or give them with "
                             "--bodies") from None
        if result.returncode:
            raise BatchError(f"gh api graphql failed: {result.stderr.strip()}")
        found = json.loads(result.stdout)["data"]["repository"]
        for number, commit in chunk:
            pull = found.get(f"p{number}") or {}
            if (pull.get("mergeCommit") or {}).get("oid") == commit and isinstance(pull.get("body"), str):
                edited, merged_at = pull.get("lastEditedAt"), pull.get("mergedAt")
                rendered = pull.get("bodyHTML") if isinstance(pull.get("bodyHTML"), str) else ""
                bodies[number] = body(pull["body"], bool(edited and merged_at and edited > merged_at), rendered)
    return bodies


def read_bodies(path: Path) -> dict[int, Body]:
    """Descriptions given as JSON: {"<number>": {"body": "<description>", "html": "<GitHub's rendering>", "edited":
    true}}, "edited" for one edited after the merge. A description given with no rendering ({"<number>":
    "<description>"}, or no "html") places nothing: only the rendering says which lines GitHub shows. An entry may
    also say how its description reaches the batch, as a string, "author_route": one other than "META" withholds it,
    so that its "body", and its "html" if given, must be empty, BatchError otherwise, and its pull request's `Place:`
    and `Graph:` lines count for nothing, which a note says (graph_claims). Other members, such as "head",
    "key_lines", "author" or "title", are ignored."""
    data = json.loads(path.read_text(encoding="utf-8"))
    bodies = {}
    for number, value in (data.items() if isinstance(data, dict) else []):
        if isinstance(value, dict) and isinstance(value.get("body"), str):
            rendered = value.get("html") if isinstance(value.get("html"), str) else None
            if not isinstance(route := value.get("author_route", "META"), str):
                raise BatchError(f"{path}: the author_route of #{number} is not a string")
            if (withheld := route != "META") and (value["body"] or value.get("html") not in (None, "")):
                raise BatchError(f"{path}: the entry of #{number} withholds its description (its author_route is not "
                                 '"META") but gives text: a withheld entry\'s body, and its html if given, are empty')
            bodies[int(number)] = body(value["body"], value.get("edited") is True, rendered, withheld)
        elif isinstance(value, str):
            bodies[int(number)] = body(value)
        else:
            raise BatchError(f"{path}: expected an object of pull request numbers and descriptions")
    if not isinstance(data, dict):
        raise BatchError(f"{path}: expected an object of pull request numbers and descriptions")
    return bodies


def place_lines(text: str, pattern: re.Pattern = PLACE) -> list[str]:
    """The values of a description's `Place:` lines (or `Graph:` lines, with *pattern* GRAPH), read from its Markdown,
    for the notes on lines GitHub's rendering does not show (visible_lines reads that, and only it counts): lines of
    their own, as Markdown ends lines (at a line feed or a carriage return only), indented by less than four columns,
    outside fenced code blocks and HTML comments, which the rendered description does not show as text, possibly after
    the markers of a list item, a quotation, a heading or a table row (BLOCK_MARKERS), a table row's closing pipe
    aside, and with emphasis or code around the label (LABEL_MARKUP). A fence closes only on a line of at most three
    spaces, a run of its own character at least as long, and nothing after it but spaces and tabs; a line holding `<!--`
    anywhere opens a comment that runs to the next `-->`."""
    found, fence, comment = [], None, False
    for line in re.split(r"\r\n|\r|\n", text):
        if comment:
            comment = "-->" not in line
            continue
        if fence:
            if re.fullmatch(rf" {{0,3}}{re.escape(fence[0])}{{{len(fence)},}}[ \t]*", line):
                fence = None
            continue
        if match := FENCE.match(line):
            fence = match.group(1)
            continue
        if "<!--" in line:
            comment = "-->" not in line[line.index("<!--") + 4:]
            continue
        if line.expandtabs(4)[:4] == "    ":
            continue  # An indented code block, or a line too deep to be one of its own.
        line = line.strip(" \t")
        line = line[BLOCK_MARKERS.match(line).end():]
        if markup := LABEL_MARKUP.match(line):
            line = markup.group(1) + line[markup.end():].rstrip("*_`")
        if match := pattern.fullmatch(line.rstrip(" \t|") if line.endswith("|") else line):
            found.append(match.group(1))
    return found


# Elements that hold no content and have no end tag.
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}


class VisibleLines(html.parser.HTMLParser):
    """The lines of plain text of a rendered description's top-level paragraphs, split at `<br>`: what GitHub shows as
    lines of their own. A line that holds any element (a link, code, emphasis, an image), or that an element spans,
    is left out, as is everything in another element: a list, a quotation, a table, a code block, a `<details>`."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.lines: list[str] = []
        self.depth, self.inner, self.paragraph, self.tainted, self.current = 0, 0, False, False, []

    def flush(self) -> None:
        text = "".join(self.current).strip(" \t\n")
        if text and not self.tainted:
            self.lines.append(text)
        self.current, self.tainted = [], self.inner > 0

    def handle_starttag(self, tag: str, attrs) -> None:
        if self.paragraph:
            if tag == "br":
                self.flush()
                return
            self.tainted = True
            self.inner += tag not in VOID
        elif tag == "p" and self.depth == 0:
            self.paragraph, self.inner, self.tainted, self.current = True, 0, False, []
        elif tag not in VOID:
            self.depth += 1

    def handle_startendtag(self, tag: str, attrs) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        if self.paragraph:
            if tag == "p" and self.inner == 0:
                self.flush()
                self.paragraph = False
            elif tag not in VOID and self.inner:
                self.inner -= 1
        elif tag not in VOID and self.depth:
            self.depth -= 1

    def handle_data(self, data: str) -> None:
        if self.paragraph:
            self.current.append(data)


def visible_lines(rendered: str, pattern: re.Pattern = PLACE) -> list[str]:
    """The values of the `Place:` lines (or `Graph:` lines, with *pattern* GRAPH) that GitHub's rendering of a
    description shows as lines of plain text in a top-level paragraph (VisibleLines)."""
    parser = VisibleLines()
    parser.feed(rendered)
    parser.close()
    return [match.group(1) for line in parser.lines if (match := pattern.fullmatch(line))]


def placed_module(value: str) -> str | None:
    """The module a `Place:` line's value names, or None if it names none (parse_place)."""
    try:
        return parse_place(value)[0]
    except ValueError:
        return None


def parse_place(value: str) -> tuple[str, str, str | None]:
    """The module, field and topic title a `Place:` line gives: `<module> -> <field>`, and ` | <topic title>` after
    them when it names the topic; ValueError if it is anything else. The module is written as scripts/taxonomy.json
    keys it, a path of Lean identifiers without `.lean`, and the field as `<subject>/<field>` or
    `<subject>/<field>/<subfield>`, a subfield at any depth. A title is one line of at most TITLE_LIMIT printable
    characters, none of UNSAFE, with no address (`://`), which GitHub would read as a reference, and no math the site
    would not show as such (math_findings), as the folder pages show it.
    The error never repeats the line's text, which is untrusted."""
    match = PLACE_VALUE.fullmatch(value)
    if not match:
        raise ValueError("it is not `<module> -> <field>` or `<module> -> <field> | <topic>`")
    module, to, title = match.group("module", "to", "title")
    if not MODULE.fullmatch(module) or module.split("/", 1)[0] not in wiki.LIBRARIES:
        raise ValueError("it names no module of the five libraries, as a path without `library/` and `.lean`")
    if title is not None and (len(title) > TITLE_LIMIT or not title.isprintable() or UNSAFE & set(title)
                              or "://" in title):
        raise ValueError(f"its topic is not one line of at most {TITLE_LIMIT} printable characters free of "
                         f"{''.join(sorted(UNSAFE))} and of addresses")
    if title is not None and any(math_findings(f"# {title}\n")):
        raise ValueError("its topic holds a math delimiter that does not pair, or a math span that opens or closes on "
                         "a space, which the site would show as typed")
    return module, to, title


def default_title(head: str, module: str) -> str:
    """The topic title of a module a `Place:` line names without one: its docstring's `# ` heading, as a page title,
    else its name, as generate_wiki titles a module's page, or, for a name that says nothing (GENERIC), its folder's.
    The module's file is read where *head* has it (library_folders): at the top in a commit from before the libraries
    moved under library/, as a batch made then and verified after the move needs."""
    library, *rest = module.split("/")
    place = library_folders(head).get(library) or wiki.source_folder(library)
    text = (blob(head, Path(place, *rest).with_suffix(".lean").as_posix()) or b"").decode("utf-8", "replace")
    *folder, name = module.split("/")
    return (wiki.page_title(wiki.module_heading(text))
            or wiki.topic_title(folder[-1] if name in GENERIC and len(folder) > 1 else name))


# The libraries' folders library_folders read, by repository and commit: only for a commit named by its full id.
_LIBRARY_FOLDERS: dict[tuple[str, str], dict[str, str]] = {}


def library_folders(commit: str) -> dict[str, str]:
    """Each library's folder at *commit*, by its name, as that commit's lakefile.toml gives it: its srcDir followed by
    its name (library/<library>, or library/tests/<library> for a test library), or its name alone at the top in a
    commit from before that layout, which has no srcDir. Empty for a commit whose lakefile.toml cannot be read."""
    key = (str(wiki.ROOT), commit)
    if key in _LIBRARY_FOLDERS:
        return _LIBRARY_FOLDERS[key]
    try:
        lakefile = tomllib.loads((blob(commit, "lakefile.toml") or b"").decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        lakefile = {}
    libraries = lakefile.get("lean_lib", [])
    found = {library["name"]: Path(library.get("srcDir", "."), library["name"]).as_posix()
             for library in (libraries if isinstance(libraries, list) else [])
             if isinstance(library, dict) and isinstance(library.get("name"), str)
             and isinstance(library.get("srcDir", "."), str)}
    if re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit):
        _LIBRARY_FOLDERS[key] = found
    return found


def fields_of(taxonomy: dict) -> set[str]:
    """Every place a module may go: each subject's fields and subfields, at any depth, as
    `<subject>/<field>[/<subfield>...]`."""
    return {f"{subject}/{path}" for subject, entry in taxonomy["subjects"].items()
            for path, _ in wiki.taxonomy_folders(entry.get("fields", []))}


def placement_of(module: str, placements: dict) -> dict | None:
    """The entry that places *module*: its own, else its nearest placed folder's (generate_wiki.placement)."""
    found = wiki.placement(tuple(module.split("/")), placements)
    return found[1] if found else None


def subject_of(module: str, taxonomy: dict) -> str | None:
    """The subject an unplaced module's pages go under, in its `not-yet-classified/` folder, as generate_wiki takes it
    from its library's folder; None when the taxonomy has no such subject, and the module gets no pages."""
    library, folder = module.split("/")[:2]
    subject = wiki.LIBRARIES[library].get(folder, folder)
    return subject if subject in taxonomy["subjects"] else None


@functools.lru_cache(maxsize=2)
def lean_index(commit: str):
    """Autoform's index of the Lean sources of *commit*, read from git, as the scoped sync reads a base. The last two
    are kept, by commit, so that an earlier batch recomputed from the same base (earlier_left) reads it once; callers
    only read an index."""
    from autoform_cli.lean import index_project

    with tempfile.TemporaryDirectory(prefix="atlas-batch-") as folder:
        root = Path(folder).resolve()
        sync.extract_tree(seen(commit), root, sync.lean_source)
        return index_project(root, exclude_roots=sync.EXCLUDED)


def in_topic(page: str, to: str, title: str, folder: str | None = None, heading=None, topics=None) -> bool:
    """Whether a page, by path from the roadmap, sits where the placement (*to*, *title*) lays out its module's pages
    (generate_wiki.topic_node): in the topic's folder, the one a placement names (*folder*, generate_wiki.topic_folders)
    or else the title's slug, or right in the field for a topic of one page, either of them possibly within the field's
    parts, however deeply they nest. With *heading* (folder_headings), the title a folder's page gives, by the folder's
    path from the roadmap, a folder whose page carries the topic's title is its folder too, whatever its name: one an
    editor named, or a part that holds the topic. With *topics*, the field's topics as (title, folder) pairs
    (field_topics), a page is in one topic only, that of the innermost topic folder on its path (topic_of_page)."""
    return topic_spot(page, to, title, folder, heading, topics) is not None


def topic_spot(page: str, to: str, title: str, folder: str | None = None, heading=None, topics=None) -> str | None:
    """Where a page sits in the placement (*to*, *title*)'s layout (in_topic): "folder" in the topic's folder, or a
    part, a card or any folder within it, "field" right in the field, or within its parts, as a topic of one page is;
    None for a page elsewhere."""
    if not page.startswith(f"{to}/"):
        return None
    owner = topic_of_page(page, to, heading, {(title, folder)} | set(topics or ()))
    if owner is None:
        rest = page[len(to) + 1:].split("/")
        # Right in the field, or in its parts, is where a topic of one page goes, unless its placements name a folder.
        return "field" if folder is None and all(re.fullmatch(r"part-\d+", name) for name in rest[:-1]) else None
    titles, named = owner
    return "folder" if title in titles and (folder is None or named == folder) else None


def topic_of_page(page: str, to: str, heading=None, topics=frozenset()) -> tuple[frozenset[str], str | None] | None:
    """The topic, of the field *to*'s *topics* given as (title, folder) pairs, whose folder holds a page, by path from
    the roadmap, as its titles (the titles whose slugs name one folder are one topic's) and the folder its placements
    name, if any: the innermost topic folder on its path, so that a page is in one topic only; None for a page in no
    topic's folder. A topic's folder is the one its placements name (*folder*), right in the field; else the folder of
    its title's slug, right in the field or within its parts, however deeply they nest; with *heading* (folder_headings)
    also such a folder, or a part, whose page carries its title, and a title the page of a folder a slug or a key names
    carries is that topic's too."""
    rest = page[len(to) + 1:].split("/")[:-1]
    keyed: dict[str, set[str]] = {}
    slugs: dict[str, set[str]] = {}
    for title, folder in topics:
        (keyed.setdefault(folder, set()) if folder is not None else slugs.setdefault(wiki.slugify(title), set())).add(title)
    titles = {title for title, folder in topics if folder is None}
    found = None
    at = to
    for depth, name in enumerate(rest):
        if not all(re.fullmatch(r"part-\d+", above) for above in rest[:depth]):
            break
        at = f"{at}/{name}"
        part = re.fullmatch(r"part-\d+", name) is not None
        group, key = set(), None
        if not part and depth == 0 and name in keyed:
            group, key = set(keyed[name]), name
        elif not part and name in slugs:
            group = set(slugs[name])
        if heading is not None and (carried := heading(at)) in titles:
            # The title the folder's page carries is that folder's topic's too: with a slug or a key that names the
            # folder, one topic of several titles, as titles whose slugs name one folder are.
            group.add(carried)
        if group:
            found = (frozenset(group), key)
        if not part:
            break
    return found


def field_topics(placements: dict, named: dict) -> dict[str, frozenset[tuple[str, str | None]]]:
    """Each field's topics, by field, as the (title, folder) pairs in_topic takes: a topic's title and the folder its
    placements name (*named*, generate_wiki.topic_folders), if any."""
    topics: dict[str, set[tuple[str, str | None]]] = {}
    for spot in placements.values():
        if isinstance(spot, dict) and isinstance(spot.get("to"), str) and isinstance(spot.get("title"), str):
            topics.setdefault(spot["to"], set()).add((spot["title"], named.get((spot["to"], spot["title"]))))
    return {to: frozenset(pairs) for to, pairs in topics.items()}


@functools.cache
def folder_headings(commit: str):
    """The title each folder's page gives at *commit*, by the folder's path from the roadmap (the title of its
    first `# ` heading, sync_wiki.heading_title), or None for a folder with no page or no such heading, or for a
    field's or a subfield's folder: what in_topic matches a topic's title against. The pages are read as every page of
    a commit is (blob): in the checkout's folder, graph/ or blueprint/, whichever folder *commit* has its wiki in."""
    taxonomy = taxonomy_at(commit)
    subjects = fields_of(taxonomy) if isinstance(taxonomy.get("subjects"), dict) else set()

    @functools.cache
    def heading(folder: str) -> str | None:
        if folder in subjects:
            # A field's or a subfield's folder is no topic's, whatever its page's title (as topic_folders has it).
            return None
        text = (blob(commit, roadmap_path(f"{folder}/README.md")) or b"").decode("utf-8", "replace")
        return next((sync.heading_title(line) for line in text.splitlines() if line.startswith("# ")), None)
    return heading


def module_pages(head: str, index) -> dict[str, set[str]]:
    """The pages that already stand for a declaration of each module at *head*, by path from the roadmap: those whose
    row links the declaration, holds it back or lists it as a duplicate, read as the sync reads rows (link_rows)."""
    pages: dict[str, set[str]] = {}
    for _, row in link_rows(head):
        try:
            names = {name for name in (sync.lean_name(row), sync.held_name(row)) if name}
            names.update(sync.duplicate_names(row))
            legacy_name = sync.legacy_pair(row)
            page = sync.page_name(row) if names or legacy_name else None
        except (ValueError, TypeError, AttributeError, KeyError):
            continue
        modules = {library_module(declaration.path.as_posix()) for name in names
                   if (declaration := index.declarations.get(name)) is not None}
        if legacy_name:
            # A row an earlier sync wrote with only a module and a name.
            modules.add(library_module(legacy_name[0].replace(".", "/") + ".lean"))
        for module in modules - {None}:
            pages.setdefault(module, set()).add(page)
    return pages


@dataclass
class Placement:
    module: str
    to: str
    title: str
    # Where it comes from: a pull request's `Place:` line ("#123") or the module whose declarations it took.
    source: str
    # The folder its topic's placements name (generate_wiki.topic_folders), which it names too, so that it survives
    # the placements it joins.
    folder: str | None = None


@dataclass
class PlacementPlan:
    added: list[Placement] = field(default_factory=list)
    dropped: list[str] = field(default_factory=list)
    # The modules new since the base that stay unplaced, each with where its pages go: its subject's
    # `not-yet-classified/` folder, or nowhere for a folder with no subject.
    unplaced: list[tuple[str, str | None]] = field(default_factory=list)
    # The older modules a pull request in the range changed that get no pages, in a folder that is no subject.
    subjectless: list[str] = field(default_factory=list)
    # What an editor may want to know: `Place:` lines left out, and why; modules whose declarations came from places
    # that disagree; modules that already have pages.
    notes: list[str] = field(default_factory=list)

    # Placements that stay but take the folder their topic's placements name from a placement the batch drops, each by
    # its module with its new entry (carried_folders).
    carried: dict[str, dict[str, str]] = field(default_factory=dict)

    def entries(self) -> dict[str, dict[str, str]]:
        return {item.module: {"to": item.to, "title": item.title, **({"folder": item.folder} if item.folder else {})}
                for item in self.added}

    def edits(self) -> tuple[dict[str, dict[str, str]], list[str]]:
        """The placements the taxonomy gains, by module, and the modules whose placements it loses (placed): a carried
        placement loses its entry for the one naming the folder."""
        return self.entries() | self.carried, sorted(self.dropped + list(self.carried))


def placement_plan(base: str, head: str, bodies: dict[int, str], indexes=None) -> PlacementPlan:
    """The taxonomy changes a batch from *base* to *head* makes, before its sync.

    A module that no placement covers, neither its own nor its folder's (see placement_of), is placed:
    1. as a `Place:` line of a pull request merged in the range asks, when that pull request's merge changed the module
       and the line names a field or subfield the taxonomy has; lines that disagree about one module place it nowhere.
       A line that names no topic takes the topic of 2 when it names the same field, else the module's own title
       (default_title);
    2. else, if the module is new since *base*, where the declarations it has took their place at *base*: the module
       each of them was in at *base*, placed as the taxonomy at *head*, or else at *base*, places it, when all of them
       agree on one place and none came from an unplaced module. A proof that moves a wanted statement, with its name,
       into a new module so takes that statement's place.
    A placement never contradicts where a module's pages already are (see module_pages, in_topic): the sync moves no
    page, so a module with a page outside the topic it would get is noted and left as it is, for a graph pull request
    that moves its pages too; a proof's module, whose moved statement's page is already in that topic, is placed. A
    changed module that gets no pages, in a folder that is no subject, is listed (PlacementPlan.subjectless), and such
    a module older than the base is never placed: the scoped sync would give pages only to its new declarations. A
    `Place:` line of a description edited after the merge, or one GitHub does not show as a line of plain text, is left
    out, with a note (Body, visible_lines). A module that no
    longer exists at *head*, neither as a file nor as a folder, loses its own placement. Mathlib's entries
    (`Mathlib/...`) are not the project's modules and stay. *indexes* gives the Lean indexes of *base* and *head* (see
    lean_index), read otherwise."""
    taxonomy, old = taxonomy_at(head), taxonomy_at(base)
    placements, old_placements, places = taxonomy["placements"], old.get("placements", {}), fields_of(taxonomy)
    files, old_files = tree_files(head), tree_files(base)
    modules = {module for path in files if (module := library_module(path))}
    old_modules = {module for path in old_files if (module := library_module(path))}
    # Folders as the taxonomy names them, from the module path of each file (wiki.module_parts): a folder of
    # library/<library>/... is the library's folder <library>/..., in a commit from before that layout too.
    folders = {"/".join(parts[:end]) for path in files for parts in [wiki.module_parts(path)] for end in range(1, len(parts))}
    plan = PlacementPlan()

    @functools.cache
    def read_indexes():
        return indexes or (lean_index(base), lean_index(head))

    @functools.cache
    def pages() -> dict[str, set[str]]:
        return module_pages(head, read_indexes()[1])

    # 2 first, as 1 may take its topic.
    inherited: dict[str, tuple[str, str, str]] = {}
    unsure: dict[str, str] = {}
    new = sorted(module for module in modules - old_modules if placement_of(module, placements) is None)
    if new:
        old_index, index = read_indexes()
        names: dict[str, list[str]] = {}
        for name, declaration in index.declarations.items():
            if (module := library_module(declaration.path.as_posix())) in new:
                names.setdefault(module, []).append(name)
        for module in new:
            spots, sources = set(), set()
            for name in sorted(names.get(module, [])):
                before = old_index.declarations.get(name)
                if before is None:
                    continue
                source = "/".join(wiki.module_parts(before.path))
                spot = placement_of(source, placements) or placement_of(source, old_placements)
                spots.add((spot["to"], spot["title"]) if spot else None)
                sources.add(source)
            if len(spots) == 1 and None not in spots:
                (to, title), = spots
                if to in places:
                    inherited[module] = (to, title, ", ".join(sorted(sources)))
                else:
                    unsure[module] = (f"{module} is left unplaced: its declarations' place, {to}, is no field or "
                                      "subfield of the taxonomy")
            elif len(spots) > 1:
                unsure[module] = (f"{module} is left unplaced: its declarations came from modules placed differently "
                                  f"or not at all ({', '.join(sorted(sources))})")

    asked: dict[str, dict[tuple[str, str], list[int]]] = {}
    for number, commit in merged_pull_requests(base, head):
        if number not in bodies or getattr(bodies[number], "withheld", False):
            continue
        # Only GitHub's rendering says which lines it shows as plain text; the Markdown's reading serves the notes.
        rendered = getattr(bodies[number], "html", None)
        written = place_lines(bodies[number])
        lines = visible_lines(rendered) if rendered is not None else []
        if not lines and not written:
            continue
        if getattr(bodies[number], "edited", False):
            plan.notes.append(f"#{number}: its `Place:` lines are left out: its description was edited after the merge")
            continue
        if rendered is None:
            plan.notes.append(f"#{number}: its `Place:` lines are left out: its rendering is not known")
            continue
        shown = {placed_module(value) for value in lines}
        if hidden := [value for value in written if (module := placed_module(value)) and module not in shown]:
            plan.notes.append(f"#{number}: {len(hidden)} `Place:` line(s) left out: GitHub does not show them as "
                              "lines of plain text")
        own = {module for path in changed_between(f"{commit}^1", commit) if (module := library_module(path))}
        for value in lines:
            try:
                module, to, title = parse_place(value)
            except ValueError as error:
                plan.notes.append(f"#{number}: a `Place:` line is left out: {error}")
                continue
            if module not in modules:
                plan.notes.append(f"#{number}: `{module}` is left unplaced: main has no such module")
            elif module not in own:
                plan.notes.append(f"#{number}: `{module}` is left unplaced: the pull request's merge does not change it")
            elif to not in places:
                plan.notes.append(f"#{number}: `{module}` is left unplaced: its line names no field or subfield of the "
                                  "taxonomy")
            elif placement_of(module, placements) is not None:
                plan.notes.append(f"#{number}: `{module}` keeps its place: the taxonomy already places it")
            else:
                if title is None:
                    title = (inherited[module][1] if module in inherited and inherited[module][0] == to
                             else default_title(head, module))
                numbers = asked.setdefault(module, {}).setdefault((to, title), [])
                if number not in numbers:
                    numbers.append(number)
    chosen: dict[str, Placement] = {}
    for module, spots in sorted(asked.items()):
        if len(spots) == 1:
            (to, title), numbers = next(iter(spots.items()))
            chosen[module] = Placement(module, to, title, ", ".join(f"#{number}" for number in numbers))
        else:
            asking = ", ".join(f"#{number}" for numbers in spots.values() for number in numbers)
            plan.notes.append(f"`{module}` is left unplaced: {asking} ask for different places")
    for module in new:
        if module not in asked and module in inherited:
            to, title, sources = inherited[module]
            chosen[module] = Placement(module, to, title, sources)
        elif module not in asked and module in unsure:
            plan.notes.append(unsure[module])
    named = wiki.topic_folders(placements, taxonomy.get("subjects"))
    if missing := missing_folders(head, named):
        raise SystemExit("; ".join(missing))
    topics = field_topics(placements, named)
    for module, item in sorted(chosen.items()):
        item.folder = named.get((item.to, item.title))
        elsewhere = sorted(page for page in pages().get(module, ())
                           if not in_topic(page, item.to, item.title, named.get((item.to, item.title)),
                                           folder_headings(head), topics.get(item.to)))
        if module in old_modules and subject_of(module, taxonomy) is None:
            plan.notes.append(f"`{module}` is left unplaced: it is older than the batch, in a folder with no subject, so "
                              "the batch would give pages only to its new declarations; placing it is a graph pull "
                              "request that also runs the sync over the whole project")
        elif elsewhere:
            plan.notes.append(f"`{module}` is left unplaced: it already has pages outside the topic `{item.title}` of "
                              f"`{item.to}`, such as `{elsewhere[0]}`, which a placement would not move; placing it is "
                              "a graph pull request that moves them")
        else:
            plan.added.append(item)
    placed = {item.module for item in plan.added}
    plan.unplaced = [(module, subject_of(module, taxonomy)) for module in new if module not in placed]
    changed = {module for path in changed_between(base, head) if (module := library_module(path)) in modules}
    plan.subjectless = sorted(module for module in changed - set(new) - placed
                              if placement_of(module, placements) is None and subject_of(module, taxonomy) is None)
    plan.dropped = sorted(key for key in placements if key.split("/", 1)[0] in wiki.LIBRARIES
                          and key not in modules and key not in folders)
    for key, entry, note in carried_folders(placements, plan.dropped, plan.entries()):
        plan.carried[key] = entry
        plan.notes.append(note)
    return plan


def missing_folders(commit: str, named: dict[tuple[str, str], str]) -> list[str]:
    """generate_wiki.missing_folders at *commit*, read from Git: the folders the placements name (*named*) that are no
    folder right in their field with its folder page; make stops on them before it writes anything, and verify too."""
    if not named:
        return []
    pages = {roadmap_path(f"{to}/{folder}/README.md") for (to, _), folder in named.items()}
    found = set()
    for entry in git("ls-tree", "-z", "--full-tree", seen(commit), "--", *sorted(pages)).decode().split("\0"):
        # A folder page is a regular file: not a folder, a link or a submodule of that name.
        if entry and (meta := entry.split("\t", 1))[0].split()[:2] in (["100644", "blob"], ["100755", "blob"]):
            found.add(meta[1].removeprefix(roadmap_path()).removesuffix("/README.md"))
    return wiki.missing_folders(named, found.__contains__, card_folders(commit).__contains__)


def card_folders(commit: str) -> set[str]:
    """The folders of *commit*'s roadmap that are cards, by path from the roadmap: those whose folder page's own row
    says so (docs/graph/cards.md), each row read as the sync reads it (link_rows) and joined to its page by its subject
    as Autoform finds it, over the links folder's defaults (sync.effective, sync.subject_of)."""
    defaults = blob(commit, f"{links_folder()}/_defaults.json")
    template = {} if defaults is None else sync.template_of(defaults)
    roadmap = sync.LINKS.parent / "roadmap"
    found = set()
    for _, row in link_rows(commit):
        # A card's own row says so, as the sync reads it; the defaults give only where the row's page is.
        if "card" not in (row.get("extensions") or {}).get(sync.OWN, {}):
            continue
        page, _ = sync.subject_of(sync.merged(row, template))
        if page is not None and page.name == "README.md" and page.parent.is_relative_to(roadmap):
            found.add(page.parent.relative_to(roadmap).as_posix())
    return found


def carried_folders(placements: dict, dropped: list[str], added: dict) -> list[tuple[str, dict, str]]:
    """The placements that take over the folder of their topic (generate_wiki.topic_folders) from the placements
    *dropped*, of modules that no longer exist, when none of the topic's other placements, among *placements* without
    *dropped* and with *added*, names it: the first of them by module, with its entry naming the folder and a note.
    Without it the topic's pages would move to the folder of its title; a dropped placement never stays, as it would
    go on placing what a later module of its name holds."""
    removed = set(dropped)
    survivors = {key: spot for key, spot in placements.items() if key not in removed} | added
    carried = []
    for topic, folder in sorted(wiki.topic_folders(placements).items()):
        keys = sorted(key for key, spot in survivors.items() if (spot["to"], spot["title"]) == topic)
        if keys and not any(survivors[key].get("folder") for key in keys):
            gone = min(key for key in dropped if (placements[key]["to"], placements[key]["title"]) == topic
                       and placements[key].get("folder"))
            carried.append((keys[0], {**survivors[keys[0]], "folder": folder},
                            f"The placement of `{keys[0]}` now names the folder `{folder}` of topic {topic[1]!r} in "
                            f"{topic[0]}, which the dropped placement of `{gone}`, a module that no longer exists, "
                            "named."))
    return carried


def placed(taxonomy: dict, added: dict[str, dict[str, str]], dropped: list[str]) -> dict:
    """*taxonomy*, as taxonomy_at gives it, with the placements *added* and without those *dropped*, as make writes them
    (write_placements). ValueError for a module placed already that is not dropped, or a dropped one that is not
    placed; SystemExit if the folders the placements then name are no folders their topics can take
    (generate_wiki.topic_folders), checked before anything is written."""
    placements, removed = taxonomy.get("placements", {}), set(dropped)
    if overlap := sorted((placements.keys() - removed) & added.keys()):
        raise ValueError(f"already placed: {', '.join(overlap)}")
    if missing := sorted(removed - placements.keys()):
        raise ValueError(f"no such placement: {', '.join(missing)}")
    after = {key: value for key, value in placements.items() if key not in removed} | added
    wiki.topic_folders(after, taxonomy.get("subjects"))
    return fragments.with_placements(taxonomy, dict(sorted(after.items(), key=lambda item: item[0].encode())))


def write_placements(added: dict[str, dict[str, str]], dropped: list[str], root: Path, folder: str) -> list[str]:
    """Delete the placements *dropped* and write those *added*, each a file of its own in the wiki's *folder* of the
    checkout at *root* (fragments.remove_placement, write_placement), so that a module both name is rewritten; returns
    the files, by path from the repository's root."""
    for module in dropped:
        fragments.remove_placement(module, root, folder)
    for module, entry in sorted(added.items()):
        fragments.write_placement(module, entry, root, folder)
    return [fragments.placement_path(module, folder) for module in sorted(set(dropped) | added.keys())]


def placement_changes(older: str, newer: str) -> dict[str, str | None]:
    """The placements' files (PLACEMENT_FILE) that differ between the commits or trees *older* and *newer*, read in the
    checkout's folder (seen), by path from the repository's root, each with its blob at *newer*, or None for none."""
    tokens = git("diff", "--raw", "--no-renames", "-z", "--no-abbrev", seen(older), seen(newer), "--").split(b"\0")
    return {path: None if meta.split()[4] == b"D" else meta.split()[3].decode()
            for meta, raw in zip(tokens[0::2], tokens[1::2])
            if meta.startswith(b":") and PLACEMENT_FILE.fullmatch(path := os.fsdecode(raw))}


def placement_entries(lines: list[str]) -> list[tuple[str, list[str]]]:
    """The entries of the lines of scripts/taxonomy.json's placements block, before the cutover, in order, each as its
    module and its lines without the comma that ends the last of them: one line, as the file writes an entry, or
    several, as a hand edit may leave one. ValueError if the lines are not such entries."""
    entries, number = [], 0
    while number < len(lines):
        if not PLACEMENT_START.match(lines[number]):
            raise ValueError(f"scripts/taxonomy.json: not a placement entry: {lines[number][:80]}")
        for last in range(number, len(lines)):
            if last > number and PLACEMENT_START.match(lines[last]):
                raise ValueError(f"scripts/taxonomy.json: a placement entry does not end before the next one: "
                                 f"{lines[number][:80]}")
            chunk = lines[number:last + 1]
            comma = chunk[-1].endswith(",")
            text = "\n".join(chunk)[:-1] if comma else "\n".join(chunk)
            try:
                entry = json.loads("{" + text + "}")
            except ValueError:
                continue
            if len(entry) == 1 and isinstance(next(iter(entry.values())), dict):
                entries.append((next(iter(entry)), chunk[:-1] + [chunk[-1][:-1] if comma else chunk[-1]]))
                number = last + 1
                break
        else:
            raise ValueError(f"scripts/taxonomy.json: a placement entry does not end: {lines[number][:80]}")
    return entries


def edit_placements(text: str, added: dict[str, dict[str, str]], dropped: list[str]) -> str:
    """scripts/taxonomy.json's *text* with the placements *added* and without those *dropped*, as make wrote them before
    the cutover, which merge_placements writes again to re-check a refresh or a trailing merge of then. Each added entry
    is one line, as the file writes it, right after the entry whose module comes last before its own in plain string
    order, or first if none does: its place depends on the entries, not on when it is added, as the sync placed a links
    file's rows. A dropped entry loses all its lines, and every other line stays as it is, an entry over several lines
    included. ValueError if the placements block cannot be read entry by entry (placement_entries); SystemExit if the
    folders the edited placements name are no folders their topics can take (generate_wiki.topic_folders)."""
    lines = text.split("\n")
    try:
        start = lines.index(' "placements": {')
        end = next(number for number in range(start + 1, len(lines)) if lines[number] in (" }", " },"))
    except (ValueError, StopIteration):
        raise ValueError("scripts/taxonomy.json has no placements block") from None
    entries = placement_entries(lines[start + 1:end])
    keys, removed = {key for key, _ in entries}, set(dropped)
    if overlap := sorted((keys - removed) & set(added)):
        raise ValueError(f"already placed: {', '.join(overlap)}")
    if missing := sorted(removed - keys):
        raise ValueError(f"no such placement: {', '.join(missing)}")
    kept = [(key, chunk) for key, chunk in entries if key not in removed]
    for key, spot in sorted(added.items()):
        line = f"  {json.dumps(key, ensure_ascii=False)}: {json.dumps(spot, ensure_ascii=False)}"
        at = max(((other, number) for number, (other, _) in enumerate(kept) if other < key), default=(None, -1))[1]
        kept.insert(at + 1, (key, [line]))
    block = [line for number, (_, chunk) in enumerate(kept)
             for line in chunk[:-1] + [chunk[-1] + ("," if number < len(kept) - 1 else "")]]
    edited = "\n".join(lines[:start + 1] + block + lines[end:])
    before, after = json.loads(text), json.loads(edited)
    expected = {key: value for key, value in before["placements"].items() if key not in removed} | added
    if after["placements"] != expected or {**after, "placements": None} != {**before, "placements": None}:
        raise ValueError("editing the placements changed something else")
    # The folders the placements name, as the wiki will read them, checked before anything is written.
    wiki.topic_folders(after["placements"], after.get("subjects"))
    return edited


@dataclass(frozen=True)
class Release:
    """A planned page that a batch leaves for an editor and that waits for the pages of some of the declarations the
    batch withholds for it (--release): its article id, the open pull request that narrows the page and links it to the
    declaration that states it, that declaration, which stays withheld, and those declarations, which the batch gives
    pages all the same (release_plan)."""
    article: str
    number: int
    stating: str
    names: tuple[str, ...]


def parse_release(value: str) -> Release:
    """The release that *value* writes, as --release and the `Graph-sync-release:` trailer write it; ValueError when it
    writes none, names a declaration twice, or releases the declaration it names as the one that states the page."""
    match = RELEASE.fullmatch(value.strip(GIT_SPACE))
    if match is None:
        raise ValueError(f"`{value.strip(GIT_SPACE)}` is not a release: write `af_<24 hexadecimal digits>@<pull request>:"
                         "<the declaration that states the page>=<declaration>[,<declaration>...]`")
    stating, names = match.group(3), tuple(match.group(4).split(","))
    if len(set(names)) != len(names):
        raise ValueError(f"`{value.strip(GIT_SPACE)}` names a declaration twice")
    if stating in names:
        raise ValueError(f"`{value.strip(GIT_SPACE)}` releases `{stating}`, the declaration it names as the one that states the "
                         "page: that one stays withheld, for the split pull request to link the page to")
    return Release(match.group(1), int(match.group(2)), stating, names)


def release_argument(value: str) -> Release:
    """parse_release, for --release: argparse shows the message of what it raises."""
    try:
        return parse_release(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from None


def release_trailers(message: str) -> list[Release]:
    """The releases that the `Graph-sync-release:` trailers of a commit message's trailer block (trailer_lines) write,
    in order; BatchError for one that writes none."""
    found = []
    for line in trailer_lines(message):
        key, colon, value = line.partition(":")
        if colon and key == RELEASE_TRAILER:
            try:
                found.append(parse_release(value))
            except ValueError as error:
                raise BatchError(f"the batch's {RELEASE_TRAILER} trailer cannot be read: {error}") from None
    return found


def read_held(path: Path) -> frozenset[str]:
    """The article ids of the hold list *path* (--held): one a line, maybe followed by blanks and a `#` comment, with
    blank lines and `#` comments between. BatchError, naming the line, for any other line, or a file it cannot read."""
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise BatchError(f"the hold list {path} cannot be read: {error}") from None
    found = set()
    for number, line in enumerate(text.splitlines(), 1):
        if not (stripped := line.strip()) or stripped.startswith("#"):
            continue
        if not (match := HELD_LINE.fullmatch(stripped)):
            raise BatchError(f"the hold list {path}, line {number} (`{stripped[:80]}`), is no article id: write one "
                             "`af_<24 hexadecimal digits>` a line, with blank lines and `#` comments")
        found.add(match.group(1))
    return frozenset(found)


def held_trailers(message: str) -> list[str]:
    """The article ids that the `Graph-sync-held:` trailers of a commit message's trailer block (trailer_lines) write,
    in order; BatchError for one that writes none."""
    found = []
    for line in trailer_lines(message):
        key, colon, value = line.partition(":")
        if colon and key == HELD_TRAILER:
            if not ARTICLE_ID.fullmatch(value.strip(GIT_SPACE)):
                raise BatchError(f"the batch's {HELD_TRAILER} trailer cannot be read: `{value.strip(GIT_SPACE)[:80]}` is no "
                                 "article id")
            found.append(value.strip(GIT_SPACE))
    return found


def read_withhold(path: Path) -> list[str]:
    """The declarations the file *path* asks the batch to give no page (--withhold), sorted: one Lean name a line,
    maybe followed by blanks and a `#` comment, with blank lines and `#` comments between. BatchError, naming the line,
    for any other line or a name given twice, or for a file it cannot read."""
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise BatchError(f"the withhold list {path} cannot be read: {error}") from None
    found: dict[str, int] = {}
    for number, line in enumerate(text.splitlines(), 1):
        if not (stripped := line.strip()) or stripped.startswith("#"):
            continue
        if not (match := WITHHELD_LINE.fullmatch(stripped)):
            raise BatchError(f"the withhold list {path}, line {number} (`{stripped[:80]}`), is no declaration name: "
                             "write one Lean name a line, with blank lines and `#` comments")
        if match.group(1) in found:
            raise BatchError(f"the withhold list {path}, line {number}, names {match.group(1)} again, as line "
                             f"{found[match.group(1)]} does")
        found[match.group(1)] = number
    return sorted(found)


def withheld_trailers(message: str) -> list[str]:
    """The declarations that the `Graph-sync-withheld:` trailers of a commit message's trailer block (trailer_lines)
    name, in order; BatchError for one that names none."""
    found = []
    for line in trailer_lines(message):
        key, colon, value = line.partition(":")
        if colon and key == WITHHELD_TRAILER:
            if not WITHHELD_LINE.fullmatch(name := value.strip(GIT_SPACE)) or "#" in name:
                raise BatchError(f"the batch's {WITHHELD_TRAILER} trailer cannot be read: `{name[:80]}` is no "
                                 "declaration name")
            found.append(name)
    return found


def request_problem(names: list[str], links: "LinkPlan", index) -> str | None:
    """Why the batch cannot give no page by request to the declarations *names* (--withhold, a `Graph-sync-withheld:`
    trailer), given its link plan *links* and the Lean index *index* of the commit it is made on, or None: a name that
    is no declaration there, that the batch withholds for a planned page left for an editor already, or that a release
    gives a page (release_plan), which would then be withheld and given a page at once."""
    if unknown := [name for name in names if name not in index.declarations]:
        return (f"{', '.join(unknown[:10])} {'is' if len(unknown) == 1 else 'are'} no declaration where the batch is "
                "made")
    if overlap := sorted(set(names) & set(links.withheld)):
        return (f"{', '.join(overlap[:10])} {'is' if len(overlap) == 1 else 'are'} withheld for a planned page left "
                "for an editor already")
    if released := sorted(set(names) & {name for item in links.released for name in item.names}):
        return (f"{', '.join(released[:10])} {'is' if len(released) == 1 else 'are'} given a page by a release "
                "(--release, `Graph-sync-release:`), so cannot be withheld by request")
    return None


@dataclass(frozen=True)
class Released:
    """A release a batch applies (release_plan): the planned page's article id and path from the roadmap, the pull
    request that narrows the page and links it, the declaration it links the page to, the declarations the batch gives
    pages all the same, those still withheld for the page, that one among them, and whether the page was created after
    the batch's base, which has no row for it."""
    article: str
    page: str
    number: int
    stating: str
    names: tuple[str, ...]
    kept: tuple[str, ...]
    created: bool = False

    @property
    def value(self) -> str:
        """The release as the `Graph-sync-release:` trailer writes it."""
        return f"{self.article}@{self.number}:{self.stating}={','.join(self.names)}"


@dataclass
class Link:
    """A planned page a batch links: its article id and its path from the roadmap; the declaration it links, and the
    pull request whose `Graph:` line names the page; the file of its row, under the links folder, and the row the batch
    writes there (linked_row); and the kind the page records and the declaration's own (its Lean keyword), for the
    batch's reviewer to compare."""
    article: str
    page: str
    declaration: str
    number: int
    links_file: str
    row: dict
    kind: str = ""
    keyword: str = ""


@dataclass
class LinkPlan:
    """What a batch does for the pages that the `Graph:` lines of the pull requests it covers name (see link_plan)."""
    links: list[Link] = field(default_factory=list)
    # The planned pages it does not link, each with its path, why, and the declarations that may state it, which it
    # gives no page.
    left: list[tuple[str, str, str, list[str]]] = field(default_factory=list)
    # The other ids named, which it leaves as they are, each with the pull requests that name it and why; and those of
    # pages linked already, each with the pull requests that name it.
    unchanged: list[tuple[str, list[int], str]] = field(default_factory=list)
    linked: dict[str, list[int]] = field(default_factory=dict)
    # The descriptions whose `Graph:` lines it leaves out, and why.
    notes: list[str] = field(default_factory=list)
    # The planned pages left for an editor that wait for the pages of some of the declarations withheld for them, by
    # article id (release_plan); `left` gives each the declarations still withheld.
    released: list[Released] = field(default_factory=list)
    # The planned pages on a hold list that a `Graph:` line names, by article id, which it leaves for an editor (`left`
    # gives each its reason and the declarations it withholds) and records in `Graph-sync-held:` trailers.
    held: list[str] = field(default_factory=list)
    # The declarations given no page by request (--withhold), sorted, which it records in `Graph-sync-withheld:`
    # trailers.
    requested: list[str] = field(default_factory=list)
    # The planned pages left for an editor that an earlier merged batch left the same way, by article id, each with the
    # number of the pull request that merged that batch and its commit (earlier_left): set only for a description that
    # passes BODY_LIMIT with every list at its shortest, which then counts them under that batch.
    earlier: dict[str, tuple[int, str]] = field(default_factory=dict)
    # Whether the description, past BODY_LIMIT even with those counted, gives every planned page left for an editor by
    # its article id and the pull requests that name it, on a line for each kind of reason (describe).
    compact: bool = False

    @property
    def withheld(self) -> list[str]:
        """The declarations the batch gives no page as they may state a planned page left for an editor."""
        return sorted({name for *_, names in self.left for name in names})

    @property
    def unpaged(self) -> list[str]:
        """Every declaration the batch gives no page, as the scoped sync's --withhold takes them: those it withholds
        for a planned page, and those withheld by request."""
        return sorted({*self.withheld, *self.requested})


def numbered(numbers: list[int]) -> str:
    return ", ".join(f"#{number}" for number in numbers)


def graph_claims(base: str, head: str, bodies: dict[int, str]) -> tuple[dict[str, list[int]], list[str]]:
    """The article ids that the `Graph:` lines of the pull requests merged after *base*, up to *head*, name, each with
    the pull requests that name it, oldest first; and a note for each description whose ids are left out, and for
    each pull request whose description is not known, which leaves its `Place:` lines out too. A `Graph:`
    line counts as a `Place:` line does: only as GitHub's rendering shows it, as a line of plain text in a top-level
    paragraph (visible_lines), and in no description edited after its pull request merged or given with no rendering
    (Body). A word on such a line that starts as an article id does but is none (ARTICLE_LIKE), and a line whose label
    is `Graph:` in another case, get a note too."""
    claims: dict[str, list[int]] = {}
    notes = []
    for number, _ in merged_pull_requests(base, head):
        if number not in bodies:
            notes.append(f"#{number}: its `Place:` and `Graph:` lines are left out: its description is not known")
            continue
        if getattr(bodies[number], "withheld", False):
            notes.append(f"#{number}: its `Place:` and `Graph:` lines are left out: "
                         f"{getattr(bodies[number], 'why', Body.why)}")
            continue
        rendered = getattr(bodies[number], "html", None)
        written = {article for value in place_lines(bodies[number], GRAPH) for article in ARTICLE.findall(value)}
        values = visible_lines(rendered, GRAPH) if rendered is not None else []
        shown = [article for value in values for article in ARTICLE.findall(value)]
        odd = [word for value in values for word in ARTICLE_LIKE.findall(value) if not ARTICLE.fullmatch(word)]
        cased = len(visible_lines(rendered, ANY_CASE_GRAPH)) - len(values) if rendered is not None else 0
        if not written and not shown and not odd and not cased:
            continue
        if getattr(bodies[number], "edited", False):
            notes.append(f"#{number}: its `Graph:` line is left out: its description was edited after the merge")
            continue
        if rendered is None:
            notes.append(f"#{number}: its `Graph:` line is left out: its rendering is not known")
            continue
        if hidden := written - set(shown):
            notes.append(f"#{number}: {len(hidden)} article id(s) of a `Graph:` line left out: GitHub does not show "
                         "them on a line of plain text")
        if odd:
            notes.append(f"#{number}: {len(odd)} word(s) of its `Graph:` line that start like an article id left out: "
                         "an article id is `af_` and 24 lower-case hexadecimal digits")
        if cased:
            notes.append(f"#{number}: {cased} line(s) labelled as a `Graph:` line in another case left out: only "
                         "`Graph:` counts")
        for article in dict.fromkeys(shown):
            claims.setdefault(article, []).append(number)
    return claims, notes


def article_rows(head: str) -> dict[str, list[tuple[str, dict]]]:
    """The rows of *head*'s links folder, by their article id, each with its file (link_rows)."""
    found: dict[str, list[tuple[str, dict]]] = {}
    for path, row in link_rows(head):
        if isinstance(row.get("id"), str):
            found.setdefault(row["id"], []).append((path, row))
    return found


@dataclass(frozen=True)
class Folder:
    """A folder past autoform audit's limit (folder_sizes): its folder page, by path from the roadmap, how many
    articles it directly contains, its limit, and how many it contained on the commit the batch was made on."""
    page: str
    count: int
    limit: int
    before: int


@dataclass(frozen=True)
class Level:
    """A level of the project map wider than it shows at once (map_levels): its folder page, by path from the
    roadmap, how many parts the map draws directly below it, the most it shows at one level, and how many it drew on
    the commit the batch was made on."""
    page: str
    count: int
    limit: int
    before: int


#: roadmap_articles' answers, by checkout and tree, the last few: make and verify read the commit and its base twice
#: each, for the folders' sizes and the map's levels.
_ARTICLES: dict[tuple[str, str], tuple] = {}


def roadmap_articles(commit: str) -> tuple[dict[str, str], dict[str, str | None], dict[str, list[str]],
                                           dict[str, str | None]]:
    """The articles of *commit*'s roadmap as Autoform's graph loader finds them (autoform_cli.graph._discover_nodes
    and _article_parents): each one's page, by path from the roadmap, by its node id; each one's parent; the articles
    each directly contains; and the navigation of each folder page and of each article that contains any. The
    articles are the roadmap's regular `.md` files, hidden ones aside; an article's parent is the README.md of its own
    folder or of the nearest folder above it, and a README.md's that of the nearest folder above its own. So a
    subfolder with a README.md counts once, and the pages of a subfolder without one count in the folder above. A
    page's navigation is read as the graph loader reads it: from its annotations only
    (autoform_cli.annotations.read_links: each key's first value, in the links files' order), since its frontmatter
    holds no facts, in any case, and none on a page that names a declaration. Each call gets copies of its own, so a
    caller that changes one leaves the next call's as read."""
    from autoform_cli.annotations import read_links
    from autoform_cli.graph import _article_parents, _node_id, _normalize_value

    key = (str(wiki.ROOT), git("rev-parse", "--verify", f"{seen(commit)}^{{tree}}").decode().strip())
    if key in _ARTICLES:
        return _copied(_ARTICLES[key])
    root = Path("/roadmap")
    paths: dict[str, str] = {}
    for entry in git("ls-tree", "-r", "-z", "--full-tree", seen(commit), "--", roadmap_path()).split(b"\0"):
        if not entry:
            continue
        meta, name = entry.split(b"\t", 1)
        mode, kind, _ = meta.split()
        path = os.fsdecode(name).removeprefix(roadmap_path())
        if (kind == b"blob" and mode in (b"100644", b"100755") and path.endswith(".md")
                and not any(part.startswith(".") for part in path.split("/"))):
            paths.setdefault(_node_id(root / path, root), path)
    parents = _article_parents([SimpleNamespace(id=node, path=root / path) for node, path in paths.items()], root)
    children: dict[str, list[str]] = {}
    for node, parent in parents.items():
        if parent is not None:
            children.setdefault(parent, []).append(node)
    read = set(children) | {node for node, path in paths.items() if path == "README.md" or path.endswith("/README.md")}
    with tempfile.TemporaryDirectory(prefix="atlas-batch-folders-") as folder:
        blueprint = Path(folder).resolve() / vault()
        spots = {node: blueprint / "roadmap" / paths[node] for node in read}
        for path, data in facts_files(commit, blueprint, {str(spot) for spot in spots.values()}).items():
            (blueprint.parent / path).parent.mkdir(parents=True, exist_ok=True)
            (blueprint.parent / path).write_bytes(data)
        links = read_links(blueprint, {spot: node for node, spot in spots.items()})
    navigation: dict[str, str | None] = {}
    for node in read:
        facts = (links.facts.get(spots[node]) if links is not None else None) or {}
        value, problem = _normalize_value(node, 0, "navigation", facts.get("navigation", "topic"))
        navigation[node] = None if problem or "declaration" in facts else value
    _ARTICLES[key] = paths, parents, children, navigation
    while len(_ARTICLES) > 4:
        del _ARTICLES[next(iter(_ARTICLES))]
    return _copied(_ARTICLES[key])


def facts_files(commit: str, blueprint: Path, pages: set[str]) -> dict[str, bytes]:
    """The files of *commit*'s links folder that Autoform's reader may read a fact of *pages* from
    (autoform_cli.annotations.read_links), each page by its path in the wiki's folder *blueprint*, a copy of the
    commit's in the checkout's folder: each by its path from the repository's root there, read from Git's objects
    (kept). Every file but a row's own one is, a defaults file among them, and a row's own file whose subject names one
    of *pages*, read from its own folder or from the links folder's (the row as it is written, or as
    fragments.read_links rebases it), or that holds no row the sync reads (link_rows); every file is, when a defaults
    file gives a subject, or cannot be read. The rows about no such page, nearly all of them, are not written out for
    Autoform to read again."""
    autoform = sync.reader()
    revision, own = kept(commit)["revision"], own_folder(commit)
    files = sorted(path for path, kind in revision.entries(f"{own}/links").items() if kind == "file")
    rows = dict(link_rows(commit))
    try:
        defaults = [json.loads(data) for path, data in revision.read(
            [path for path in files if path.rsplit("/", 1)[-1] == autoform._DEFAULTS]).items()]
        every = any(not isinstance(value, dict) or "subject" in value for value in defaults)
    except (UnicodeDecodeError, ValueError, RecursionError):
        every = True
    links = str(blueprint / "links")

    def wanted(path: str) -> bool:
        mine = graph_folder.rebase(path, vault())
        row = rows.get(mine)
        if every or fragments.link_id(path, own) is None or row is None:
            return True
        ends = row.get("subject")
        bases = (links, os.path.dirname(os.path.join(blueprint.parent, mine)))
        return any(isinstance(end, dict) and autoform._local(end.get("uri"), base) in pages
                   for end in (ends if isinstance(ends, list) else []) for base in bases)

    return {graph_folder.rebase(path, vault()): data
            for path, data in revision.read([path for path in files if wanted(path)]).items()}


def _copied(read: tuple) -> tuple:
    """roadmap_articles' answer, copied: its mappings and its lists of contained articles."""
    paths, parents, children, navigation = read
    return dict(paths), dict(parents), {node: list(contained) for node, contained in children.items()}, dict(navigation)


def folder_sizes(commit: str) -> dict[str, tuple[int, int]]:
    """How many articles each article of *commit*'s roadmap that contains any directly contains, with the limit
    autoform audit sets for it (`overfull-container`), by its path from the roadmap. They are counted as Autoform's
    graph loader counts them (roadmap_articles). The limits are autoform audit's own (autoform_cli.audit): one for the
    roadmap's own README.md when it contains only folder pages, one for a `navigation: module` page and one for any
    other."""
    from autoform_cli.audit import _MAX_DIRECT_CHILDREN, _MAX_MODULE_CHILDREN, _MAX_ROOT_CHILDREN

    paths, parents, children, navigation = roadmap_articles(commit)
    sizes = {}
    for node, contained in children.items():
        page = paths[node]
        if node == "roadmap" and parents[node] is None and all(paths[child].endswith("/README.md")
                                                                for child in contained):
            sizes[page] = (len(contained), _MAX_ROOT_CHILDREN)
            continue
        sizes[page] = (len(contained), _MAX_MODULE_CHILDREN if navigation[node] == "module" else _MAX_DIRECT_CHILDREN)
    return sizes


def map_levels(commit: str) -> dict[str, int]:
    """How many parts the project map draws directly below each folder page of *commit*'s roadmap that is a part of
    it, by its path from the roadmap, counted from the folder pages and their navigation (roadmap_articles) as
    autoform audit counts them for `map-overwide` (autoform_cli.map_levels.map_widths)."""
    from autoform_cli.map_levels import map_widths

    paths, parents, _, navigation = roadmap_articles(commit)
    folders = {node for node, path in paths.items() if path == "README.md" or path.endswith("/README.md")}
    widths = map_widths({node: parents[node] if parents[node] in folders else None for node in folders},
                        {node: navigation.get(node) for node in folders})
    return {paths[node]: count for node, count in widths.items()}


def code_span(text: str) -> str:
    """*text* as a Markdown code span, its fence one backtick longer than any run of backticks in it (CommonMark), and
    padded when it starts or ends with one, so that a path holding a backtick still shows as written."""
    fence = "`" * (max((len(run) for run in re.findall(r"`+", text)), default=0) + 1)
    pad = " " if text.startswith("`") or text.endswith("`") else ""
    return f"{fence}{pad}{text}{pad}{fence}"


def overfull_folders(head: str, commit: str) -> list[Folder]:
    """The folders that the batch *commit*, made on *head*, leaves with more articles directly in them than autoform
    audit allows (folder_sizes): those it takes past their limit, and those past it already that it adds articles to."""
    before = folder_sizes(head)
    found = []
    for page, (count, limit) in sorted(folder_sizes(commit).items()):
        old, old_limit = before.get(page, (0, limit))
        if count > limit and (old <= old_limit or count > old):
            found.append(Folder(page, count, limit, old))
    return found


def overwide_levels(head: str, commit: str) -> list[Level]:
    """The levels of the project map that the batch *commit*, made on *head*, leaves wider than the map shows at one
    level (map_levels, autoform_cli.map_levels.GROUP_LIMIT parts): those it takes past it, and those past it already
    that it adds parts to. The map shows their parts in generated groups, titled as pages of the level."""
    from autoform_cli.map_levels import GROUP_LIMIT

    before = map_levels(head)
    found = []
    for page, count in sorted(map_levels(commit).items()):
        old = before.get(page, 0)
        if count > GROUP_LIMIT and (old <= GROUP_LIMIT or count > old):
            found.append(Level(page, count, GROUP_LIMIT, old))
    return found


def page_state(head: str, row: dict) -> tuple[str, str, str | None]:
    """What a batch may do for the page of *row*, a row of *head*'s wiki whose article id a `Graph:` line names: the
    page, by path from the roadmap, then "link" for a planned page it may link; "keep" for a planned page it may not
    link, and why; "linked" for a page linked to a declaration of the project already; or "none" for any other page,
    and why. It leaves the last two as they are. A planned page is a page, not a folder page, whose row has no Lean
    link, naming a declaration or a project, and no module and name an earlier sync wrote. Linking one that is a node
    still to expand (`not_ready`) is an editor's call, who expands it or links it; so is relinking one that holds a
    declaration back (`held`), and linking one that records no kind (sync_wiki.KINDS), whose sort the batch cannot
    tell (a card's main statement, say, must be a definition or a result as its card says), one that records the kind
    `instance`, as an instance gets no page and so is never a candidate (generate_wiki), one its folder page does
    not list, which the sync would stop on once it is linked (sync_wiki.page_problems), or one whose row holds anything
    but its subject, its id and, in the wiki's own extension, LINKABLE."""
    page = "?"
    try:
        page = sync.page_name(row)
        if sync.subject_path(row) is None:
            return page, "none", "its row names no one page"
        ends = sync.lean_ends(row)
        name = sync.lean_name(row)
        flagged = sync.mathlib_flag(row) if row.get("object") else False
    except (ValueError, TypeError, AttributeError, KeyError):
        return page, "none", "its row cannot be read"
    folder, _, leaf = page.rpartition("/")
    if leaf == "README.md":
        return page, "none", "it is a folder page"
    if blob(head, roadmap_path(page)) is None:
        return page, "none", "its page is missing"
    if name:
        return page, "linked", f"it is linked to `{name}` already"
    if flagged:
        return page, "none", "it credits a Mathlib declaration"
    if ends.own or ends.mathlib or ends.stated_elsewhere:
        return page, "none", "its row has a Lean link already"
    if sync.legacy_pair(row):
        return page, "none", "its row names a declaration by the module and name an earlier sync wrote"
    extensions = row.get("extensions", {})
    own = extensions.get(sync.OWN, {}) if isinstance(extensions, dict) else None
    autoform = extensions.get(sync.NAMESPACE, {}) if isinstance(extensions, dict) else None
    if isinstance(autoform, dict) and autoform.get("not_ready"):
        return page, "keep", "it is a node still to expand: expanding or linking it is an editor's call"
    if isinstance(own, dict) and "held" in own:
        return page, "keep", f"it holds `{sync.held_name(row) or 'a declaration'}` back: relinking it is an editor's call"
    if recorded_kind(row) is None:
        return page, "keep", "it records no kind, so the batch cannot tell what sort of declaration states it"
    if recorded_kind(row) == "instance":
        return page, "keep", ("it records the kind `instance`, and an instance gets no page, so no candidate can state "
                              "it: linking it is an editor's call")
    readme = (blob(head, roadmap_path(f"{folder}/README.md" if folder else "README.md"))
              or b"").decode("utf-8", "replace")
    if leaf not in {listed for block in sync.blocks(readme) if (listed := sync.own_page(block))}:
        return page, "keep", "its folder page does not list it: listing and linking it are an editor's call"
    if not (set(row) <= {"subject", "id", "extensions"} and isinstance(extensions, dict)
            and set(extensions) <= {sync.OWN} and isinstance(own, dict) and set(own) <= LINKABLE):
        return page, "keep", ("its row holds more than its kind, its counterparts and its seed: linking it is an "
                              "editor's call")
    return page, "link", None


def recorded_kind(row: dict) -> str | None:
    """The kind a page's row records under the wiki's own extension, if it is one of sync_wiki.KINDS."""
    extensions = row.get("extensions")
    own = extensions.get(sync.OWN) if isinstance(extensions, dict) else None
    kind = own.get("kind") if isinstance(own, dict) else None
    return kind if isinstance(kind, str) and kind in sync.KINDS else None


def in_topic_folder(page: str, to: str, title: str, folder: str | None = None, heading=None, topics=None) -> bool:
    """Whether a page, by path from the roadmap, sits in the folder of the topic (*to*, *title*), or in a part, a card
    or any folder within it, possibly within the field's parts, however deeply they nest: in_topic, but not right in
    the field, where any topic of the field could have put it."""
    return topic_spot(page, to, title, folder, heading, topics) == "folder"


def keyed_targets(commit: str, paths: set[str], taxonomy: dict, index=None) -> dict[str, tuple]:
    """The declarations a page may be keyed by in the Lean files *paths* of *commit*, as the sync reads them with
    *taxonomy* (wiki.load_library, sync_wiki.declaration_key), each with its target and whether it is deprecated
    (sync_wiki.deprecated): read from those files alone, with *index*, the Lean index of the whole commit, else theirs."""
    from autoform_cli.lean import index_project

    found: dict[str, tuple] = {}
    if not paths:
        return found
    with tempfile.TemporaryDirectory(prefix="atlas-batch-files-") as folder:
        root = Path(folder).resolve()
        sync.extract_tree(seen(commit), root, lambda path: path in paths, tuple(sorted(paths)))
        index = index if index is not None else index_project(root, exclude_roots=sync.EXCLUDED)
        with sync.relocated(root=root):
            for library in wiki.LIBRARIES:
                # library/<library>, or the library's own folder in a commit from before that layout.
                if not wiki.library_folder(library).is_dir():
                    continue
                for target in wiki.load_library(library, index, taxonomy)[0]:
                    if key := sync.declaration_key(target):
                        found[key] = (target, sync.deprecated(target))
    return found


def page_keys(head: str, index) -> set[str]:
    """The declarations that the rows of *head*'s wiki already stand for, as the scoped sync reads them
    (sync_wiki.scoped_plan): those a row links, holds back or lists as a duplicate, which it gives no page. The rows
    are read from Git's objects, in a folder of the checkout's name that no file is written in (sync_wiki.relocated)."""
    with tempfile.TemporaryDirectory(prefix="atlas-batch-links-") as folder:
        with sync.relocated(vault=Path(folder).resolve() / vault(), commit=head):
            rows, named, held, _ = sync.held_markers(sync.readable_rows(sync.read_annotations()), index)
            twins = sync.duplicate_markers(rows)[0]
    return set(named) | set(held) | set(twins)


def own_prerequisites(text: str, page: str = "page.md") -> tuple[list[str], list[str]] | None:
    """The targets of the links a page's own `## Depends on` holds, and those of its `## Proof depends on`, each in
    order and once, as Autoform's graph loader reads them (autoform_cli.graph._parse_node): headings in any case, and
    wrapped, titled and reference links, but nothing a code block or a comment holds. None when it cannot read the
    page."""
    from autoform_cli.graph import _parse_node

    parsed, _ = _parse_node(page, Path(page), text)
    if parsed is None:
        return None
    return list(dict.fromkeys(parsed.statement_targets)), list(dict.fromkeys(parsed.proof_targets))


def complete(target) -> bool:
    """Whether the Lean of *target* is complete, a definition or a proved result, so that it records every page its
    declaration needs: neither a wanted declaration nor one of a module that holds a `sorry` (generate_wiki)."""
    return target.statement if target.declaration in wiki.DEFINITION_DECLARATIONS else target.proof


def cut_exactly(page: str, text: str) -> bool:
    """Whether link_edits drops a page's own dependency sections exactly as Autoform reads them: what it leaves holds
    no dependency link that Autoform reads (own_prerequisites), and every other part of the page, as Autoform splits it
    (autoform_cli.markdown.article_parts), stays as it was. It does not for a heading the sync's exact match misses (in
    another case, say), or one in a code block, which the sync would cut from."""
    from autoform_cli.markdown import DEPENDENCY_SECTIONS, article_parts

    edited = sync.without_sections(text, sync.LEAN_SECTIONS) if sync.has_lean_sections(text) else text
    if own_prerequisites(edited, page) != ([], []):
        return False
    before, after = article_parts(text), article_parts(edited)
    kept = [(part.title, part.heading, part.body) for part in before.sections
            if part.title.strip().casefold() not in DEPENDENCY_SECTIONS]
    return (after.statement == before.statement
            and [(part.title, part.heading, part.body) for part in after.sections] == kept)


def linked_row(row: dict, name: str) -> dict | None:
    """*row*, a planned page's, linked to the project's declaration *name* as the sync links a page it writes
    (sync_wiki.crediting and settled): its Lean link right after its id, and without its kind and its counterparts,
    which a linked row does not carry (docs/graph/cards.md); its other keys kept, in their order. None when no such row
    credits the declaration, as when the links folder's defaults credit otherwise."""
    ends = sync.crediting(name)
    if ends is None:
        return None
    linked: dict = {}
    for key, value in row.items():
        if key == "extensions":
            extensions = {space: dict(entries) if space == sync.OWN and isinstance(entries, dict) else entries
                          for space, entries in value.items()}
            own = extensions.get(sync.OWN)
            if isinstance(own, dict):
                for dropped in ("kind", "counterpart"):
                    own.pop(dropped, None)
                if not own:
                    del extensions[sync.OWN]
            if extensions:
                linked[key] = extensions
            continue
        linked[key] = value
        if key == "id":
            linked["object"] = ends
    return linked if sync.settled(linked, name) else None


def link_plan(base: str, head: str, bodies: dict[int, str], taxonomy: dict, indexes=None,
              held: frozenset[str] = frozenset()) -> LinkPlan:
    """What a batch from *base* to *head*, which writes *taxonomy*, does for the pages that the `Graph:` lines of the
    pull requests merged in between name (graph_claims). For a planned page (page_state), each pull request that names
    it has as candidates the declarations its merge adds, documents, makes public or undeprecates, compared with its
    merge's first parent, whose sort fits the kind the page records: a theorem or a lemma for a result's kind
    (RESULT_KINDS), a definition for any other. Of them, those in the page's module or topic are those whose module
    *taxonomy* places, by its own entry or its folder's, in the topic whose folder holds the page, in it or in a part,
    a card or any folder within it (in_topic_folder); a page right in a field's folder is in no topic here. The batch
    gives a page to those still pageless: those the scoped sync from *base* takes as its own and no row stands for
    (page_keys).

    The batch links the page when one pull request names it, whose candidates in its topic are exactly one declaration,
    still pageless, which may state no other page a `Graph:` line names; it then writes the page's row as linked_row
    does and drops the page's own dependency sections (link_edits). It links a page whose own dependency sections link
    any page (own_prerequisites) only to a complete declaration (complete), whose Lean records what it needs, as a
    linked page's must (docs/graph/pages.md, "Leave no gaps"). Otherwise it links nothing, and gives
    no page to the pageless candidates in the page's topic, or to all the pageless candidates if none is there, of
    every pull request that names it: they are left for an editor (LinkPlan.left, LinkPlan.withheld). For a candidate
    gone or deprecated at *head*, it withholds as well what the merges that took it away added in the page's topic or in
    the topic of the declaration it replaces, following it through later moves and renames (successors), whatever else
    keeps the page from being linked; when that candidate was the page's one candidate in its topic, or, with none
    there, its one candidate, the page is left for an editor even with nothing to withhold. A planned page with no such
    candidate, and any other page a `Graph:` line names, is left as it is, and listed (LinkPlan.unchanged,
    LinkPlan.linked).

    A planned page on the hold list *held* (read_held, held_trailers) is never linked: it is left for an editor
    whatever else holds, withholding its candidates as any page left so, and goes to LinkPlan.held. Its candidates
    still count for the other pages, as a declaration that may state two pages states neither. An id on the list that no
    `Graph:` line names, or that names no planned page, changes nothing.
    *indexes* gives the Lean indexes of *base* and *head* (see lean_index), read otherwise."""
    plan = LinkPlan()
    claims, plan.notes = graph_claims(base, head, bodies)
    if not claims:
        return plan
    rows = article_rows(head)
    states: dict[str, tuple] = {}
    # What the own dependency sections of each page that the batch may link once its declaration is complete link.
    needs: dict[str, str] = {}
    for article, numbers in claims.items():
        found = rows.get(article, [])
        if len(found) != 1:
            plan.unchanged.append((article, numbers, "no row has this article id" if not found
                                   else "several rows have this article id"))
            continue
        path, row = found[0]
        page, state, why = page_state(head, row)
        if state == "link":
            text = blob(head, roadmap_path(page)).decode("utf-8")
            prerequisites = own_prerequisites(text, page)
            if prerequisites is None:
                state, why = "keep", "Autoform cannot read the page: linking it is an editor's call"
            elif not cut_exactly(page, text):
                state, why = "keep", ("the batch cannot drop its own dependency sections exactly as Autoform reads them: "
                                      "linking it is an editor's call")
            elif targets := list(dict.fromkeys([*prerequisites[0], *prerequisites[1]])):
                needs[article] = (f"its own dependency sections link {len(targets)} page(s), such as "
                                  f"`{targets[0].replace('`', '')}`")
        if state == "linked":
            plan.linked[article] = numbers
        elif state == "none":
            plan.unchanged.append((article, numbers, why))
        else:
            states[article] = (path, row, page, state, why)
    if not states:
        return plan
    old_index, index = indexes or (lean_index(base), lean_index(head))
    merges = merged_pull_requests(base, head)
    commits = dict(merges)
    # What each merge added, as it added it.
    added: dict[int, dict[str, object]] = {}
    for number in sorted({number for article in states for number in claims[article]}):
        commit = commits[number]
        files = {path for path in changed_between(f"{commit}^1", commit) if library_module(path)}
        after, before = keyed_targets(commit, files, taxonomy), keyed_targets(f"{commit}^1", files, taxonomy)
        added[number] = {key: target for key, (target, old) in after.items()
                         if not old and (key not in before or before[key][1])}
    wanted = set().union(*(set(keys) for keys in added.values()))
    now = keyed_targets(head, {index.declarations[key].path.as_posix() for key in wanted if key in index.declarations},
                        taxonomy, index)
    then = keyed_targets(base, {old_index.declarations[key].path.as_posix() for key in wanted
                                if key in old_index.declarations}, taxonomy, old_index)
    taken = page_keys(head, index) if wanted else set()
    # The declarations the batch gives a page: keyed at head and not deprecated there, not keyed at the base unless
    # deprecated there, and with no row standing for them.
    pageless = {key for key in wanted if key in now and not now[key][1] and (key not in then or then[key][1])
                and key not in taken}

    named = wiki.topic_folders(taxonomy["placements"], taxonomy.get("subjects"))
    topics = field_topics(taxonomy["placements"], named)

    def in_its_topic(target, page: str) -> bool:
        spot = placement_of("/".join(target.module), taxonomy["placements"])
        return spot is not None and in_topic_folder(page, spot["to"], spot["title"],
                                                    named.get((spot["to"], spot["title"])), folder_headings(head),
                                                    topics.get(spot["to"]))

    def topic_of(target) -> tuple[str, ...]:
        """The topic *taxonomy* places *target*'s module in, by its field and title; for an unplaced module, the
        `not-yet-classified/` folder of its subject, where its pages go (subject_of), else the module itself."""
        module = "/".join(target.module)
        if (spot := placement_of(module, taxonomy["placements"])) is not None:
            return spot["to"], spot["title"]
        subject = subject_of(module, taxonomy) if module.split("/", 1)[0] in wiki.LIBRARIES else None
        return (f"{subject}/not-yet-classified",) if subject else (module,)

    def fits(target, kind: str | None) -> bool:
        return kind is None or (kind in RESULT_KINDS) == (target.declaration in RESULT_KINDS)

    # What each later merge changed, and the targets of the library files it changed, after it and before it: read
    # once, for every candidate followed through it.
    changes: dict[str, set[str]] = {}
    reads: dict[str, tuple[dict, dict]] = {}

    def successors(gone: str, number: int, page: str, kind: str | None) -> tuple[list[str], bool]:
        """What later merges made of *gone*, the candidate #*number* added, which main no longer has as it was: the
        declarations that the merge that took it out of the library file holding it, or deprecated it, added in any
        library file it changed (a rename may move it to another module too), following it from file to file through
        the merges that move it, and those declarations in turn through later moves and renames. Of them, those the
        batch gives a page, of the page's sort, in the page's topic or in the topic of the declaration each replaces
        (topic_of), as a merge may add others anywhere: each judged where it was when it replaced that declaration, as
        a candidate is where the merge that added it put it, whatever later merges do with it. Only those are followed.
        With them, whether all of them were in the page's topic then."""
        # Each declaration followed, with the module that holds it then: modules, not files, as a module keeps its
        # name when the libraries' folders move (library_module), and a merge may predate that move.
        followed = {gone: "/".join(added[number][gone].module)}
        found: set[str] = set()
        elsewhere: set[str] = set()
        later = [commit for merged, commit in merges][[merged for merged, _ in merges].index(number) + 1:]
        for commit in later:
            if commit not in changes:
                changes[commit] = set(changed_between(f"{commit}^1", commit))
            changed_modules = {module for path in changes[commit] if (module := library_module(path))}
            if not set(followed.values()) & changed_modules:
                continue
            if commit not in reads:
                files = {path for path in changes[commit] if library_module(path)}
                reads[commit] = (keyed_targets(commit, files, taxonomy), keyed_targets(f"{commit}^1", files, taxonomy))
            after, before = reads[commit]
            new = {key: target for key, (target, old) in after.items()
                   if not old and (key not in before or before[key][1])}
            for key, module in list(followed.items()):
                if module not in changed_modules or key not in before or before[key][1]:
                    continue
                if key in after and not after[key][1]:
                    followed[key] = "/".join(after[key][0].module)
                    continue
                del followed[key]
                # A name that comes back, as when a rename is reverted, is followed again. Only a declaration of the
                # page's sort is followed: a helper the same merge adds is no successor, nor is what replaces it.
                for successor, target in new.items():
                    if not fits(target, kind):
                        continue
                    inside = in_its_topic(target, page)
                    if inside or topic_of(target) == topic_of(before[key][0]):
                        found.add(successor)
                        (elsewhere.add if not inside else elsewhere.discard)(successor)
                        followed[successor] = "/".join(target.module)
        at_head = keyed_targets(head, {index.declarations[key].path.as_posix() for key in found
                                       if key in index.declarations}, taxonomy, index)
        at_base = keyed_targets(base, {old_index.declarations[key].path.as_posix() for key in found
                                       if key in old_index.declarations}, taxonomy, old_index)
        kept = sorted(key for key in found if key in at_head and not at_head[key][1] and key not in taken
                      and (key not in at_base or at_base[key][1]) and fits(at_head[key][0], kind))
        return kept, not elsewhere & set(kept)

    fields = fields_of(taxonomy)
    decided = {}
    for article, (path, row, page, state, why) in sorted(states.items()):
        numbers = claims[article]
        kind = recorded_kind(row)
        each = []
        for number in numbers:
            # The merge's own candidates, as it added them: later Lean can rename, deprecate or remove one, but not
            # make the choice the merge left open.
            sorts = {key: target for key, target in added[number].items() if fits(target, kind)}
            each.append((number, sorted(sorts),
                         sorted(key for key, target in sorts.items() if in_its_topic(target, page))))
        target, vanished = None, False
        if len(numbers) > 1:
            why = f"{numbered(numbers)} name it, and the batch does not choose between them" + (f"; {why}" if why else "")
            candidates = sorted({key for _, mine, near in each for key in near or mine if key in pageless})
        else:
            number, mine, near = each[0]
            pool = near or mine
            candidates = [key for key in pool if key in pageless]
            if state == "keep":
                pass
            elif len(near) == 1 and near[0] in pageless:
                if article not in needs or complete(now[near[0]][0]):
                    target = near[0]
                else:
                    why = (f"{needs[article]}, and `{near[0]}`, its one candidate, is not complete, so its Lean may "
                           "not record all of them: linking it is an editor's call")
            elif len(pool) == 1 and (pool[0] not in now or now[pool[0]][1]):
                # Renamed, deprecated or removed since: what it became, which may get a page, is the editor's to judge.
                where = " in its topic" if near else ""
                (candidates, inside), vanished = successors(pool[0], number, page, kind), True
                why = (f"`{pool[0]}`, the one declaration{where} that #{number} adds and that could state it, is "
                       "gone or deprecated on `main` now"
                       + (", and the pull requests that took it away add these" + " in its topic" * inside
                          if candidates else ": compare what replaced it, if anything, with the page"))
            elif len(near) == 1:
                why = (f"#{number} adds one documented declaration in its topic that could state it, `{near[0]}`, which "
                       + ("a row stands for already" if near[0] in taken else "`main` had before this batch's base"))
            elif near:
                why = f"#{number} adds {len(near)} documented declarations in its topic that could state it"
            elif mine and re.sub(r"(?:/part-\d+)+$", "", page.rpartition("/")[0]) in fields:
                why = (f"#{number} adds documented declarations that could state it, but the page sits right in a "
                       "field's folder, in no topic")
            elif mine:
                why = f"#{number} adds no documented declaration in its topic that could state it, only elsewhere"
            else:
                why = f"#{number} adds no documented declaration that could state it"
        if target is None and not vanished:
            # What later merges made of a candidate that main no longer has as it was, which may state the page too.
            renamed: dict[str, tuple[list[str], str]] = {}
            for number, mine, near in each:
                for key in near or mine:
                    if (key not in now or now[key][1]) and (found := successors(key, number, page, kind))[0]:
                        renamed[key] = (found[0], " in its topic" * found[1])
            if renamed:
                candidates = sorted(set(candidates).union(*(found for found, _ in renamed.values())))
                why += "".join(f"; `{key}` is gone or deprecated on `main` now, and the pull requests that took it away "
                               "add " + ", ".join(f"`{name}`" for name in found) + where
                               for key, (found, where) in sorted(renamed.items()))
        decided[article] = (path, row, page, numbers, target, why, candidates, vanished, state)
    # A declaration that may state two pages states neither for sure.
    shared = Counter(key for *_, candidates, _, _ in decided.values() for key in candidates)
    for article, (path, row, page, numbers, target, why, candidates, vanished, state) in decided.items():
        if article in held:
            plan.held.append(article)
            names = f"{numbered(numbers)} name{'s' if len(numbers) == 1 else ''} it"
            plan.left.append((article, page, f"{names}; it is on a hold list (`{HELD_TRAILER}:`), so the batch does "
                              "not link it", candidates))
            continue
        keyword = (index.declarations[target].keyword if target in index.declarations else now[target][0].declaration
                   ) if target is not None else ""
        if target is not None and shared[target] > 1:
            target, why = None, f"`{target}`, its one candidate, may also state another page that a `Graph:` line names"
        linked = linked_row(row, target) if target is not None else None
        if target is not None and linked is None:
            target, why = None, f"no row the batch can write credits `{target}`"
        if target is not None:
            plan.links.append(Link(article, page, target, numbers[0], path, linked, recorded_kind(row) or "", keyword))
            continue
        if not (candidates or vanished) and (state == "keep" or len(numbers) > 1):
            why += ("; " + (f"#{numbers[0]} adds" if len(numbers) == 1 else f"{numbered(numbers)} add")
                    + " no candidate the batch would give a page")
        # Every reason names the pull requests that name the page.
        if not any(re.search(rf"#{number}\b", re.sub(r"`[^`]*`", "", why)) for number in numbers):
            why = f"{numbered(numbers)} name{'s' if len(numbers) == 1 else ''} it; {why}"
        if candidates or vanished:
            plan.left.append((article, page, why, candidates))
        else:
            plan.unchanged.append((article, numbers, why))
    return plan


def release_plan(plan: LinkPlan, releases: list[Release], base: str, head: str, source: str = "--release") -> LinkPlan:
    """*plan*, the link plan of a batch from *base* up to *head*, giving pages to what *releases* release: of each
    planned page one names, which the batch leaves for an editor, the declarations the batch withholds for it that
    the release names. The page stays planned and left for an editor, with the declarations still withheld for it,
    the one that states it among them (LinkPlan.left); the release goes to LinkPlan.released. BatchError, before
    anything is written, for a release of a page released twice or that the batch does not leave for an editor, of a
    declaration that the batch does not withhold for the page, such as one renamed since the release was planned, that
    names as the declaration that states the page one the batch does not withhold for it, or one that another release
    names too or gives a page (parse_release refuses a release of that declaration itself, which stays withheld), of
    a page on the hold list (LinkPlan.held), which the batch leaves whole, of one that another page left for an editor
    withholds without
    releasing it (the scoped sync gives no page to what any page withholds), of a page that has a row at *base* which
    is no planned page there (a planned page, as page_state reads it, whose row is the only one with its id), or for
    a pull request that has merged into *head* already. A page with no row at *base*, created after it, is released
    as any other the batch leaves for an editor, which makes it planned at *head*, unless a file under
    graph/links holds its article id at *base*, which may be a row the batch cannot read; Released.created
    records it. Each message starts with *source*, which names where the releases come from."""
    if not releases:
        return plan
    left = {article: (page, names) for article, page, _, names in plan.left}
    twice = sorted(article for article, count in Counter(release.article for release in releases).items() if count > 1)
    if twice:
        raise BatchError(f"{source} releases {', '.join(twice)} more than once: give each page one release")
    by_article = {release.article: release for release in releases}
    # The declaration a split links its page to is credited by that page: no other page may credit it, nor get it a page.
    stated = Counter(release.stating for release in releases)
    for release in releases:
        if stated[release.stating] > 1:
            others = sorted(other.article for other in releases if other.stating == release.stating)
            raise BatchError(f"{source} names `{release.stating}` as the declaration that states each of "
                             f"{', '.join(others)}: a declaration has one page, so two splits cannot both link to it")
        if givers := sorted(other.article for other in releases if release.stating in other.names):
            raise BatchError(f"{source} releases `{release.stating}` for {', '.join(givers)}, though it names it as "
                             f"the declaration that states {release.article}, whose split links the page to it: that "
                             "one stays withheld")

    def named(names) -> str:
        return ", ".join(f"`{name}`" for name in names) if names else "nothing for it"

    for release in releases:
        if release.article in plan.held:
            raise BatchError(f"{source} releases {release.article} (`{left[release.article][0]}`), which is on the "
                             f"hold list (`{HELD_TRAILER}:`): the batch leaves a held page whole, so release nothing "
                             "for it")
        if release.article not in left:
            raise BatchError(f"{source} releases {release.article}, which is no planned page this batch leaves for an "
                             "editor: it withholds nothing for it")
        page, names = left[release.article]
        if stray := [name for name in release.names if name not in names]:
            raise BatchError(f"{source} releases {named(stray)} for {release.article} (`{page}`), which the batch "
                             f"does not withhold for it: it withholds {named(names)}")
        if release.stating not in names:
            raise BatchError(f"{source} names `{release.stating}` as the declaration that states {release.article} "
                             f"(`{page}`), which the batch does not withhold for it: it withholds {named(names)}, and "
                             f"#{release.number} links the page to one of them")
        for other, (other_page, other_names) in left.items():
            mine = by_article[other].names if other in by_article else ()
            if other != release.article and (shared := [name for name in release.names
                                                        if name in other_names and name not in mine]):
                raise BatchError(f"{source} releases {named(shared)} for {release.article} (`{page}`), which the "
                                 f"batch also withholds for {other} (`{other_page}`): release it for both pages or "
                                 "for neither")
    rows = article_rows(base)
    for release in releases:
        page = left[release.article][0]
        found = rows.get(release.article, [])
        if found and (len(found) != 1 or page_state(base, found[0][1])[1] not in ("link", "keep")):
            raise BatchError(f"{source} releases {release.article} (`{page}`), which has a row at the batch's base "
                             f"{base} but is no planned page there")
        # A page with no row at the base was created after it, unless a file the batch cannot read holds the row.
        if not found and (holding := files_holding(base, release.article, links_folder())):
            one = len(holding) == 1
            raise BatchError(f"{source} releases {release.article} (`{page}`), which no row the batch can read has at "
                             f"its base {base}, though {', '.join(sorted(holding))} {'holds' if one else 'hold'} its "
                             f"article id there: fix {'that file' if one else 'those files'}, or release the page in a "
                             "later batch")
        if release.number in merged_numbers(head):
            raise BatchError(f"{source} names #{release.number} for {release.article} (`{page}`), which has merged "
                             "already: name the open pull request that narrows the page and links it")
    kept_left = []
    for article, page, why, names in plan.left:
        if article in by_article:
            release = by_article[article]
            names = [name for name in names if name not in release.names]
            plan.released.append(Released(article, page, release.number, release.stating,
                                          tuple(sorted(release.names)), tuple(names), not rows.get(article)))
        kept_left.append((article, page, why, names))
    plan.left = kept_left
    plan.released.sort(key=lambda item: item.article)
    return plan


def release_values(plan: LinkPlan) -> list[str]:
    """The releases *plan* applies, as the `Graph-sync-release:` trailers write them, by article id."""
    return [item.value for item in plan.released]


def in_own_folder(commit: str, paths) -> Callable[[str], str]:
    """A function that gives each of *paths* as *commit*'s own tree names it: a path in the wiki's folder, given in
    either (the checkout's, say), in *commit*'s folder (graph_folder.at, which refuses a commit with both folders or
    neither roadmap); any other path as it is. A tree written from *commit*'s index keeps *commit*'s layout, so that a batch
    from before the move to graph/ is rebuilt, and checked by its own scripts, as it was made."""
    if not any(graph_folder.under(path) for path in paths):
        return lambda path: path
    own = graph_folder.at(commit, run=git)
    return lambda path: graph_folder.rebase(path, own) if graph_folder.under(path) else path


def tree_with(commit: str, blobs: dict[str, str]) -> str:
    """The tree of *commit* with the files *blobs* gives, by path and blob, each with the mode *commit* gives it; a
    path in the wiki's folder is put in *commit*'s own folder (in_own_folder)."""
    placed = in_own_folder(commit, blobs)
    blobs = {placed(path): sha for path, sha in blobs.items()}
    with tempfile.TemporaryDirectory(prefix="atlas-batch-index-") as folder:
        environment = {**os.environ, "GIT_INDEX_FILE": str(Path(folder) / "index")}

        def run(*args: str) -> bytes:
            return subprocess.run(["git", "-C", str(wiki.ROOT), *args], env=environment, capture_output=True,
                                  check=True).stdout

        run("read-tree", commit)
        for path, sha in sorted(blobs.items()):
            mode = run("ls-files", "-s", "-z", "--", f":(literal){path}").split(b" ", 1)[0].decode() or "100644"
            run("update-index", "--cacheinfo", f"{mode},{sha},{path}")
        return run("write-tree").decode().strip()


@dataclass
class PlacementMerge:
    """scripts/taxonomy.json merged placement by placement (merge_placements), as a refresh merged it before the
    cutover: its bytes, main's file with the batch's own placement edits written as make wrote them, and its placements
    by where their entry comes from: those main alone changed, each with its entry before and on main (None for none),
    those the batch alone changed, and those both changed alike."""
    data: bytes
    main: dict[str, tuple[dict | None, dict | None]] = field(default_factory=dict)
    batch: list[str] = field(default_factory=list)
    both: list[str] = field(default_factory=list)


# The keys of a placement as make writes one and the wiki reads it (generate_wiki.topic_folders): its topic's field
# and title, and the optional folder the topic's pages take.
PLACEMENT_KEYS = (frozenset({"to", "title"}), frozenset({"to", "title", "folder"}))


def placements_of(data: bytes, where: str) -> tuple[str, dict[str, dict]]:
    """The text of a scripts/taxonomy.json and its placements: BatchError unless it is strict JSON
    (fragments.strict_loads), an object whose "placements" maps modules to entries as make writes them, each an object
    of PLACEMENT_KEYS whose values are strings that are not blank, which edit_placements and topic_folders read; the
    first entry that is not one is named."""
    try:
        text = data.decode("utf-8")
        value = fragments.strict_loads(text)
    except ValueError as error:
        raise BatchError(f"{TAXONOMY_PATH} {where} cannot be read ({error})", NEW_BATCH, ": ") from None
    placements = value.get("placements") if isinstance(value, dict) else None
    if not isinstance(placements, dict):
        raise BatchError(f"{TAXONOMY_PATH} {where} has no placements, one object of modules' entries", NEW_BATCH, ": ")
    for key, entry in sorted(placements.items()):
        if not (isinstance(entry, dict) and frozenset(entry) in PLACEMENT_KEYS
                and all(isinstance(item, str) and item.strip() for item in entry.values())):
            raise BatchError(f"{TAXONOMY_PATH} {where} places {key} as {json.dumps(entry, ensure_ascii=False)[:200]}, "
                             "not as make writes a placement: `to` and `title`, with an optional `folder`, each a "
                             "string that is not blank", NEW_BATCH)
    return text, placements


def merge_placements(base: bytes, batch: bytes, main: bytes) -> PlacementMerge:
    """scripts/taxonomy.json merged three ways, placement by placement: from *base*, the file where the batch and main
    part, the batch's file and main's. The placements the batch alone adds, changes or removes are
    written onto main's file as make writes them (edit_placements), so that the bytes are those a batch made on main
    would write for them, and every other line is main's. BatchError, saying to make a new batch, for a module the two
    place differently, a removal against a change included, and for a batch file that is not *base*'s with the batch's
    placement edits written as make writes them: a batch changes nothing else in the file, so nothing else conflicts."""
    (was_text, was), (ours_text, ours), (theirs_text, theirs) = (
        placements_of(base, "where the batch was made"), placements_of(batch, "on the batch"),
        placements_of(main, "on main"))

    def edited(text: str, placed: dict, keys: list[str], entries: dict, where: str) -> str:
        """*text*, whose placements are *placed*, with the entry *entries* gives each of *keys*, or none."""
        try:
            return edit_placements(text, {key: entries[key] for key in keys if key in entries},
                                   [key for key in keys if key in placed])
        except (ValueError, SystemExit, LookupError, TypeError, AttributeError) as error:
            # The writer's own refusals, and what topic_folders makes of a taxonomy of another shape: the data's.
            raise BatchError(f"the batch's placements cannot be written onto {TAXONOMY_PATH} {where} "
                             f"({type(error).__name__}: {error})", NEW_BATCH, ": ") from None

    own = sorted(key for key in was.keys() | ours.keys() if was.get(key) != ours.get(key))
    if edited(was_text, was, own, ours, "where the batch was made") != ours_text:
        raise BatchError(f"the batch's {TAXONOMY_PATH} is not the file where it was made with its placement edits "
                         "written as make writes them", NEW_BATCH)
    # Placement by placement: one only a side adds, changes or removes takes that side's entry, or none, and one both
    # set alike takes that.
    found, merged, conflicts = PlacementMerge(b""), {}, []
    for key in sorted(was.keys() | ours.keys() | theirs.keys()):
        before, mine, other = was.get(key), ours.get(key), theirs.get(key)
        if mine == other:
            if mine != before:
                found.both.append(key)
        elif other == before:
            found.batch.append(key)
        elif mine == before:
            mine = other
            found.main[key] = (before, other)
        else:
            conflicts.append(key)
            continue
        if mine is not None:
            merged[key] = mine
    if conflicts:
        raise BatchError(f"the batch and main place {len(conflicts)} module{'s' * (len(conflicts) != 1)} differently "
                         f"in {TAXONOMY_PATH}: {', '.join(conflicts[:10])}{', …' if len(conflicts) > 10 else ''}",
                         NEW_BATCH)
    found.data = edited(theirs_text, theirs, found.batch, merged, "on main").encode("utf-8")
    return found


def placement_merge(base: str, commit: str, onto: str) -> PlacementMerge:
    """merge_placements of scripts/taxonomy.json at *base*, *commit* and *onto*: BatchError if one of them has none, as
    `git ls-tree` says (blob), which leaves the merge none (readable_taxonomy); a file a tree has that git cannot read
    is the runner's to fix, never the commits'."""
    texts = [blob(rev, TAXONOMY_PATH) for rev in (base, commit, onto)]
    if any(data is None for data in texts):
        raise BatchError(f"merged into {onto}, the batch leaves no {TAXONOMY_PATH}", NEW_BATCH, ": ")
    return merge_placements(*texts)


@functools.cache
def configured_drivers() -> frozenset[str]:
    """The names of the merge drivers git's configuration defines (merge.<name>.driver), every scope included."""
    result = subprocess.run(["git", "-C", str(wiki.ROOT), "config", "--name-only", "--get-regexp",
                             r"^merge\..*\.driver$"], capture_output=True, text=True)
    if result.returncode not in (0, 1):
        raise RunnerError(f"git config could not list the merge drivers (exit {result.returncode}: "
                          f"{result.stderr.strip()}): fix git's configuration")
    return frozenset(key[len("merge."):-len(".driver")] for key in result.stdout.split())


@functools.cache
def named_drivers(tree: str) -> frozenset[str]:
    """The merge drivers the .gitattributes files of *tree* name (`merge=<name>`), in an attribute or a macro."""
    listing = git("ls-tree", "-r", "-z", "--name-only", "--full-tree", tree).split(b"\0")
    paths = [os.fsdecode(path) for path in listing if path == b".gitattributes" or path.endswith(b"/.gitattributes")]
    return frozenset(token[len("merge="):] for data in blobs([f"{tree}:{path}" for path in paths], raw=True).values()
                     if data
                     for token in data.decode("utf-8", "replace").split() if token.startswith("merge="))


# A version as `git --version` gives it, major.minor and maybe .patch, then the end or a delimiter that no digit or
# letter is: `2.43.0`, `2.43.0.windows.1`, `2.43.0-rc1` and `2.40.1 (Apple Git-143)`, not `2.43junk`.
GIT_VERSION = re.compile(r"git version (\d+)\.(\d+)(?:\.\d+)?(?=$|[^0-9A-Za-z])")


@functools.cache
def git_version() -> str | None:
    """What `git --version` prints, when it runs and exits 0; None otherwise."""
    try:
        result = subprocess.run(["git", "--version"], capture_output=True, text=True)
    except OSError:
        return None
    return result.stdout.strip() if result.returncode == 0 else None


def runner_preflight() -> None:
    """RunnerError when git is older than GIT_MINIMUM, naming the version found; and, naming its first, when
    $GIT_DIR/info/attributes has an active line: one that, past a UTF-8 byte order mark that starts the file and
    leading blanks, is neither blank nor a `#` comment. Git applies that file above the tree's own attributes, whatever
    the command line says, to every merge, checkout and comparison, and no narrower rule holds: even an attribute that
    changes no file can steer rename detection (`-diff`), or be a macro some tree defines. main runs it before any
    command does anything, and merge_outside before each merge."""
    minimum = ".".join(map(str, GIT_MINIMUM))
    found = git_version()
    match = GIT_VERSION.match(found or "")
    if not match or tuple(map(int, match.groups())) < GIT_MINIMUM:
        raise RunnerError(f"the tool needs git {minimum} or later, for the --attr-source its merges pass: this runner "
                          f"has {found or 'no git that runs and says its version'}. Run it with a newer git")
    path = Path(git("rev-parse", "--path-format=absolute", "--git-path", "info/attributes").decode().strip())
    if not path.is_file():
        return
    lines = path.read_text(encoding="utf-8", errors="replace").removeprefix("\ufeff").split("\n")
    for number, line in enumerate(lines, 1):
        if (text := line.strip(" \t\r")) and not text.startswith("#"):
            raise RunnerError(f"{path}, line {number} (`{text}`), is an active line: git applies that file above the "
                              "tree's own attributes, whatever the command line says, to every merge, checkout and "
                              "comparison, so the tool runs only where it has blank and comment lines alone. Run it "
                              "from a clone whose info/attributes has no active line, or comment the lines out in "
                              "this one")


def merge_outside(ours: str) -> None:
    """RunnerError when something outside the tree could still change a merge into *ours* that merge_run pins: an
    active line of $GIT_DIR/info/attributes (runner_preflight), or a merge driver git's
    configuration defines under a name the merge reaches, git's own (BUILTIN_DRIVERS) or one that the .gitattributes
    files of *ours* name, which git would run instead of its own. A driver nothing names is harmless."""
    runner_preflight()
    if (drivers := configured_drivers()) and (reached := sorted(drivers & (BUILTIN_DRIVERS | named_drivers(ours)))):
        raise RunnerError(f"git's configuration defines the merge driver{'s' * (len(reached) > 1)} "
                          f"{', '.join(reached)}, which a merge would run instead of git's own: run the tool where "
                          f"{'they are' if len(reached) > 1 else 'it is'} not configured")


def pin_git() -> None:
    """Make every git command the tool runs from now on, and those of the sync it runs, read MERGE_CONFIG and
    CHECKOUT_CONFIG after the runner's configuration (GIT_CONFIG_COUNT, which only an explicit `git -c` outranks),
    with no system attributes (GIT_ATTR_NOSYSTEM) and no other tree's (GIT_ATTR_SOURCE unset): main calls it first."""
    count = int(os.environ.get("GIT_CONFIG_COUNT") or 0)
    for at, (key, value) in enumerate((*MERGE_CONFIG, *CHECKOUT_CONFIG), count):
        os.environ[f"GIT_CONFIG_KEY_{at}"], os.environ[f"GIT_CONFIG_VALUE_{at}"] = key, value
    os.environ["GIT_CONFIG_COUNT"] = str(count + len(MERGE_CONFIG) + len(CHECKOUT_CONFIG))
    os.environ["GIT_ATTR_NOSYSTEM"] = "1"
    os.environ.pop("GIT_ATTR_SOURCE", None)


def merge_run(ours: str, theirs: str, *options: str) -> subprocess.CompletedProcess:
    """`git merge-tree --write-tree` of *theirs* into *ours*, the one way the tool merges (merge_tree, split_conflicts),
    so that every runner gets the same tree and conflicts: with MERGE_SETTINGS; with the attributes of *ours*'s tree
    alone (--attr-source, over any attr.tree or GIT_ATTR_SOURCE; no system attributes, no core.attributesFile); and
    with git's own merge drivers, unless merge_outside refuses."""
    merge_outside(ours)
    return subprocess.run(["git", "-C", str(wiki.ROOT), *MERGE_SETTINGS, f"--attr-source={ours}", "merge-tree",
                           "--write-tree", "--no-messages", *options, ours, theirs], capture_output=True,
                          env={**os.environ, "GIT_ATTR_NOSYSTEM": "1"})


def merge_tree(onto: str, commit: str) -> tuple[bool, str, list[str]]:
    """Whether `git merge-tree` merges *commit* into *onto* cleanly, the tree it writes, and the files it cannot
    merge (merge_run). A commit whose wiki is in the other folder than *onto*'s (a batch from before the move to
    graph/, merged into main after it) is merged in *onto*'s folder: its side and their merge base are read there
    (graph_folder.laid_out), so that the move is no change of either side, and git's rename detection neither holds
    back a page the batch adds in a folder main moved (a conflict of file location) nor leaves one it adds in a new
    folder under the old name (a tree with both folders). Such a merge is not the one git makes of the two, which is
    what lands: the caller counts it clean only when both are in one folder (same_folder), and else merges as refresh
    does (refreshed_tree). It is read from their one merge base: two commits with several, which git would merge
    from a virtual base of its own, are a BatchError."""
    options, theirs = ["--name-only", "-z"], commit
    own = graph_folder.at(onto, run=git)
    if (other := graph_folder.at(commit, run=git)) != own:
        bases = git("merge-base", "--all", onto, commit).decode().split()
        if len(bases) != 1:
            raise BatchError(f"{onto}, whose wiki is in {own}/, and {commit}, whose wiki is in {other}/, have "
                             f"{len(bases)} merge bases, not one: a merge across the move is read from one merge base",
                             NEW_BATCH)
        options.insert(0, f"--merge-base={graph_folder.laid_out(bases[0], own, run=git)}")
        theirs = graph_folder.laid_out(commit, own, run=git)
    result = merge_run(onto, theirs, *options)
    if result.returncode not in (0, 1):
        raise RunnerError(f"git merge-tree could not merge {commit} into {onto} (exit {result.returncode}: "
                          f"{result.stderr.decode('utf-8', 'replace').strip()}): git itself failed, which says nothing "
                          f"of the commits. Run the tool with a working git {'.'.join(map(str, GIT_MINIMUM))} or later")
    tree, *conflicted = [os.fsdecode(path) for path in result.stdout.split(b"\0") if path]
    return not result.returncode, tree, conflicted


def same_folder(onto: str, commit: str) -> bool:
    """Whether *commit*'s wiki is in the folder *onto*'s is (graph_folder.at): only then is a clean merge_tree of the
    two the merge git makes, the one that lands. A commit in the other folder, a batch from before the move to graph/
    merged into main after it, lands right only once refreshed, which writes it in main's folder (refreshed_tree)."""
    return graph_folder.at(onto, run=git) == graph_folder.at(commit, run=git)


def readable_taxonomy(tree: str, onto: str) -> None:
    """BatchError when the merge into *onto* whose tree is *tree* leaves no scripts/taxonomy.json, which `git ls-tree`
    says without failing (blob), or leaves it unreadable, placing a module twice say: the merged content's problem.
    A git that fails to read a file the tree has is the runner's (RunnerError, through refresh_problem)."""
    if (data := blob(tree, TAXONOMY_PATH)) is None:
        raise BatchError(f"merged into {onto}, the batch leaves no {TAXONOMY_PATH}", NEW_BATCH, ": ")
    try:
        fragments.strict_loads(data.decode("utf-8"))
    except ValueError as error:
        raise BatchError(f"merged into {onto}, the batch leaves scripts/taxonomy.json unreadable ({error})", NEW_BATCH,
                         ": ") from None


def refreshed_tree(head: str, commit: str, through: str, onto: str, since: str,
                   retired: str | None = None) -> tuple[str, PlacementMerge]:
    """The tree refresh writes when it merges the commit of main *onto* into *head*, the head of the pull request of the
    batch *commit*, made on *through*: the batch itself, or a refresh of it that merges the commit of main *since*
    (*through* for the batch). The one function refresh and the re-check of a refresh (check_refresh) use, so that they
    cannot disagree. It is always the batch's merge into *onto*: `git merge-tree`'s tree, every file merged but
    scripts/taxonomy.json, which is merged placement by placement from *through*, the batch's file and main's
    (merge_placements), with the merged placements; for a legacy refresh (check_refresh), the retired baseline is
    *retired*, the blob it holds. BatchError, saying why and to make a new batch, unless every rule holds:

    - the batch and *onto* come before the cutover (legacy): a batch made after it needs no refresh, git merging each
      of its placements and rows as a file of its own, so that a conflict there is a real one, and one made before it
      does not merge into a main after it, which no longer has the files it changes;
    - (*onto*, *head*), the pair the push and the merge queue merge, must conflict, or *head* would need no refresh,
      and only in scripts/taxonomy.json, or the retired baseline given; a *head* whose wiki is in the other folder than
      *onto*'s needs one, however its merge goes (same_folder);
    - (*onto*, the batch) may merge cleanly; otherwise it may conflict only in those files;
    - no module the batch and main place differently, scripts/taxonomy.json readable once merged, and the retired
      baseline as *onto* has it when main dropped it before (leaves_main_retired);
    - and, for a refresh of a refresh, the tree is the one *head* merged into *onto* gives, with the taxonomy merged
      the same way from *since*, its merge base: else the push would carry a change that merge does not make."""
    def refuse(why: str) -> BatchError:
        return BatchError(why, NEW_BATCH)

    def listed(paths: list[str]) -> str:
        return ", ".join(paths[:10]) + (", …" if len(paths) > 10 else "")

    if not legacy(through):
        raise refuse(f"the batch {commit} was made after the cutover, on {through}: each of its placements and rows "
                     "is a file of its own, which git merges alone, so that it needs no refresh, and a file git cannot "
                     f"merge into {onto} is one entity both sides change, a real conflict")
    if not legacy(onto):
        raise refuse(f"the batch {commit} was made before the cutover, on {through}, and {onto} comes after it: main "
                     "no longer has the files the batch changes")
    resolved = (TAXONOMY_PATH, RETIRED_PATH) if retired else (TAXONOMY_PATH,)

    def merged_files(tree: str, placements: PlacementMerge) -> str:
        taxonomy = git("hash-object", "-w", "--stdin", data=placements.data).decode().strip()
        return tree_with(tree, {TAXONOMY_PATH: taxonomy, **({RETIRED_PATH: retired} if retired else {})})

    clean, head_tree, conflicted = merge_tree(onto, head)
    if clean and same_folder(onto, head):
        raise BatchError(f"{head} merges cleanly into {onto}", "it needs no refresh, and a new head would only dismiss "
                         "its approvals", ": ")
    if others := [path for path in conflicted if path not in resolved]:
        raise refuse(f"{'the batch' if head == commit else head} no longer merges cleanly into {onto}: git cannot merge "
                     f"{listed(others)}")
    tree = head_tree
    if head != commit:
        _, tree, conflicted = merge_tree(onto, commit)
        if others := [path for path in conflicted if path not in resolved]:
            raise refuse(f"the batch {commit} no longer merges cleanly into {onto}: git cannot merge {listed(others)}")
    placements = placement_merge(through, commit, onto)
    tree = merged_files(tree, placements)
    readable_taxonomy(tree, onto)
    if not leaves_main_retired(tree, onto):
        raise refuse(f"merged into {onto}, the batch {commit} holds {RETIRED_PATH} otherwise than main, which dropped "
                     "it before: a merge leaves it as main has it")
    if head != commit:
        actual = merged_files(head_tree, placement_merge(since, head, onto))
        if actual != tree:
            differ = sorted(os.fsdecode(path) for path in git("diff-tree", "-r", "-z", "--name-only", "--no-renames",
                                                              tree, actual).split(b"\0") if path)
            raise refuse(f"merged into {onto}, {head} gives other files than the batch {commit} merged into it: "
                         f"{listed(differ)}")
    return tree, placements


def check_refresh(commit: str, through: str, chain: list[tuple[str, str]], legacy: bool = False) -> None:
    """Check that each refresh in *chain* (refresh_links) of the batch *commit*, made on *through*, is exactly what
    refresh writes for its first parent and the commit of main it merges: its tree (refreshed_tree) and its whole
    message (refresh_message), so that a refresh with a line added is refused everywhere, not counted in one place and
    left out in another; when *legacy*, as legacy refreshes (legacy_problem): its tree, with the retired baseline as it
    holds it, and not its message (RETIRED_PATH). BatchError otherwise, naming the files that differ or the message."""
    if legacy and (problem := legacy_problem(commit, through, tuple(chain))):
        raise BatchError(problem, NEW_BATCH)
    head, since = commit, through
    for link, onto in chain:
        retired = git("rev-parse", f"{link}:{RETIRED_PATH}").decode().strip() if legacy else None
        tree, placements = refreshed_tree(head, commit, through, onto, since, retired)
        have = git("rev-parse", f"{link}^{{tree}}").decode().strip()
        if have != tree:
            differ = sorted(os.fsdecode(path) for path in git("diff-tree", "-r", "-z", "--name-only", "--no-renames",
                                                              tree, have).split(b"\0") if path)
            raise BatchError(f"{link} is not the refresh of the batch {commit} with main at {onto} that refresh "
                             f"writes: {', '.join(differ[:10])}{', …' if len(differ) > 10 else ''} "
                             f"differ{'s' * (len(differ) == 1)}", NEW_BATCH)
        if not legacy and commit_message(link) != refresh_message(commit, through, onto, placements):
            raise BatchError(f"{link} is not the refresh of the batch {commit} with main at {onto} that refresh "
                             "writes: its message differs from the one refresh writes",
                             f"{NEW_BATCH}, or push the refresh as refresh wrote it")
        head, since = link, onto


def check_trail(commit: str, chain: list[tuple[str, str]]) -> None:
    """Check that each trailing merge in *chain* (trail_links) of the batch *commit* merges the commit of main it names
    into its first parent as git merges them, from git alone: its message carries the batch's trailers, the lines of
    its trailer block with a batch's key, byte for byte (batch_claim); every file `git merge-tree` of its two parents
    merges cleanly (merge_tree) is the merge's, byte for byte and mode for mode, present or absent; and each file git
    cannot merge is one a trailing merge may resolve, a folder page, or, between commits from before the cutover
    (legacy), a links file or the taxonomy too (FOLDER_PAGE, TRAIL_PATHS), with its parents' mode, resolved as the
    exact three-way merge of the two parents' files from their one merge base (merge_problem), but for the retired
    baseline (RETIRED_PATH); and its two parents have their wiki in one folder and their data in one layout: a
    trailing merge across the move to graph/ is refused, as the batch crosses it by a refresh, and so is one across the
    cutover, as the batch is made again. BatchError otherwise, naming the trailing merge and the files."""
    def listed(paths: list[str]) -> str:
        return ", ".join(paths[:10]) + (", …" if len(paths) > 10 else "")

    trailers_wanted = batch_claim(commit)
    for link, onto in chain:
        if batch_claim(link) != trailers_wanted:
            raise BatchError(f"{link} does not carry the trailers of the batch {commit}, byte for byte")
        ours = git("rev-parse", f"{link}^1").decode().strip()
        if not same_folder(ours, onto):
            # git's merge of a batch from before the move with main after it is no merge checked here (merge_tree):
            # a batch crossed the move by a refresh, which wrote it in main's folder (refreshed_tree), and since the
            # cutover it is made again. The advice is part of why, which trail_problem reports alone.
            raise BatchError(f"{link} is a trailing merge across the move: it merges {onto}, whose wiki is in "
                             f"{graph_folder.at(onto, run=git)}/, into {ours}, whose wiki is in "
                             f"{graph_folder.at(ours, run=git)}/; a batch crossed the move by a refresh, which wrote "
                             f"it in main's folder, and since the cutover none is written: {NEW_BATCH}")
        if (before := legacy(ours)) != legacy(onto):
            raise BatchError(f"{link} is a trailing merge across the cutover: it merges {onto} into {ours}, which hold "
                             "the graph's data in different layouts (scripts/graph/fragments.py), and a batch does not "
                             f"cross the cutover; {NEW_BATCH}")
        if not leaves_main_retired(link, onto):
            raise BatchError(f"{link} holds {RETIRED_PATH} otherwise than {onto}, which comes after main dropped it: a "
                             "trailing merge leaves it as main has it")
        _, tree, conflicted = merge_tree(ours, onto)
        resolvable = TRAIL_PATHS if before else FOLDER_PAGE
        if others := [path for path in conflicted if not resolvable.fullmatch(path) and path != RETIRED_PATH]:
            entities = not before and any(PLACEMENT_FILE.fullmatch(path) or sync.LINKS_FILE.fullmatch(path)
                                          for path in others)
            cause = (": since the cutover, a placement or a row is a file of its own, which git cannot merge only "
                     "when both sides change it, a real conflict") if entities else ""
            raise BatchError(f"git cannot merge {listed(others)} when {link} merges {onto} into {ours}, which a "
                             f"trailing merge may not resolve{cause}")
        differ = [os.fsdecode(path) for path in git("diff-tree", "-r", "-z", "--name-only", "--no-renames", tree,
                                                    link).split(b"\0") if path]
        if changed := sorted(path for path in differ if path not in conflicted
                             and (path != RETIRED_PATH or before_retirement(onto))):
            raise BatchError(f"{link} changes {listed(changed)}, which git merges cleanly from {ours} and {onto}")
        if not conflicted:
            continue
        bases = git("merge-base", "--all", ours, onto).decode().split()
        if len(bases) != 1:
            raise BatchError(f"{ours} and {onto}, which {link} merges, have {len(bases)} merge bases, not one")
        for path in conflicted:
            if path == RETIRED_PATH:
                # Nothing reads its bytes: on a main from before it dropped the file, it stays a regular file that both
                # parents and the merge hold so; after, it is main's, as checked above (RETIRED_PATH).
                if before_retirement(onto) and not holds_retired(ours, onto, link):
                    raise BatchError(f"{link} resolves {path} otherwise than a trailing merge may: before main dropped "
                                     "the file, it keeps it only as a regular file that both its parents hold so")
                continue
            modes = [mode_of(rev, path) for rev in (ours, onto, link)]
            if modes[2] != modes[0] or modes[2] != modes[1]:
                raise BatchError(f"{link} gives {path} the mode {modes[2]}, where {ours} gives it {modes[0]} and "
                                 f"{onto} {modes[1]}: a trailing merge keeps a resolved file's mode")
            # *path* is as git gave it for these commits, in their own folder: read it there (raw), never in the
            # checkout's, so that a trailing merge from before the move to graph/ reads the same after it.
            if problem := merge_problem(path, *(blob(rev, path, raw=True) for rev in (bases[0], ours, onto, link))):
                raise BatchError(f"{link} does not resolve {path} as the three-way merge of {ours} and {onto} from "
                                 f"{bases[0]}: {problem}")


def mode_of(commit: str, path: str) -> str | None:
    """The mode of the file *path* at *commit*, as `git ls-tree` gives it, or None for no entry."""
    entry = git("ls-tree", "--full-tree", commit, "--", path)
    return entry.split(b" ", 1)[0].decode() if entry else None


def holds_retired(*commits: str) -> bool:
    """Whether each of *commits* holds the retired baseline as a regular file (RETIRED_PATH)."""
    return all(mode_of(commit, RETIRED_PATH) == "100644" for commit in commits)


@functools.cache
def before_retirement(state: str) -> bool:
    """Whether *state*, a commit of main's first-parent history, comes before main dropped the retired baseline: no
    commit of its first-parent history deletes the file, so that it is the parent of the first one to, or an ancestor of
    that parent (RETIRED_PATH)."""
    return not git("log", "--first-parent", "--no-renames", "--diff-filter=D", "--format=%H", state, "--",
                   RETIRED_PATH).strip()


def leaves_main_retired(merged: str, onto: str) -> bool:
    """Whether *merged*, a commit or tree that merges the commit of main *onto*, leaves the retired baseline as *onto*
    has it, mode and blob or no entry, as every merge into a main that dropped the file must, restored since or not,
    whether or not git can merge it; a merge into a main from before then holds it as its own rules say
    (before_retirement, RETIRED_PATH)."""
    return before_retirement(onto) or (git("ls-tree", "--full-tree", merged, "--", RETIRED_PATH)
                                       == git("ls-tree", "--full-tree", onto, "--", RETIRED_PATH))


def legacy_problem(commit: str, through: str, chain: tuple[tuple[str, str], ...]) -> str | None:
    """Why the refreshes *chain* (refresh_links) of the batch *commit*, made on *through*, are no legacy refreshes, or
    None: the earlier refresh read the retired baseline where the batch was made, on the batch and on each commit of
    main it merged, and wrote it into the refresh, each a regular file, and main's states all from before it dropped the
    file (before_retirement, RETIRED_PATH)."""
    for link, onto in [(commit, through), *chain]:
        if not holds_retired(link, onto):
            return f"{link} or {onto} holds no {RETIRED_PATH} as a regular file, as a legacy refresh read and wrote it"
        if not before_retirement(onto):
            return f"{onto} comes after main dropped {RETIRED_PATH}, so no legacy refresh merged it"
    return None


def merged_side(was, ours, theirs):
    """What a three-way merge keeps of one thing, such as a row's lines or how many times a line appears, that is *was*
    at the merge base and *ours* and *theirs* on the two sides: the side that changes it, either when both change it
    alike; None when they change it differently, which is a conflict."""
    return ours if ours == theirs or theirs == was else theirs if ours == was else None


def merge_problem(path: str, was: bytes | None, ours: bytes | None, theirs: bytes | None,
                  merged: bytes | None) -> str | None:
    """Why *merged*, the file *path* of a trailing merge that git cannot merge, is not the exact three-way merge of
    *ours* and *theirs*, the files of its two parents, from *was*, their merge base's (None for no file there), or None
    when it is (check_trail).
    - scripts/taxonomy.json must be, byte for byte, what refresh writes for that merge: the placements merged placement
      by placement (merge_placements), whose refusals, such as a module the two sides place differently, are
      conflicts.
    - A links file merges row by row, by article id: each id's rows, as raw lines, are the side's that changes them, or
      both sides' when they change them alike, and an id the two change differently, or that one removes while the
      other changes it, is a conflict; a line that holds no row with an id, a blank one or the end after the last line
      feed included, merges as an id of its own. The merge's lines must be those, each as many times, in any order, so
      that no row is duplicated, reformatted or lost.
    - A folder page merges entry by entry, an entry a non-blank line, counted: the merge base's, with what either side
      adds and without what either removes, an entry the two change differently a conflict. The merge's entries must be
      those, each as many times, and keep the order each side gives the ones it has."""
    def listed(keys: list[str]) -> str:
        return ", ".join(repr(key)[:80] for key in keys[:5]) + (", …" if len(keys) > 5 else "")

    if ours is None or theirs is None or merged is None:
        return "it is missing from a parent or from the merge"
    if path == TAXONOMY_PATH:
        if was is None:
            return "it is missing where its parents part"
        try:
            want = merge_placements(was, ours, theirs).data
        except BatchError as error:
            return error.why
        return None if merged == want else ("it is not, byte for byte, the file refresh writes for that merge, the "
                                            "placements merged placement by placement")
    try:
        texts = [(data or b"").decode("utf-8") for data in (was, ours, theirs, merged)]
    except UnicodeDecodeError as error:
        return f"a file cannot be read ({error})"
    if path.endswith(".jsonl"):
        def rows(text: str) -> dict[str, tuple[str, ...]]:
            found: dict[str, list[str]] = {}
            for line in text.split("\n"):
                try:
                    row = fragments.strict_loads(line)
                except ValueError:
                    row = None
                key = row["id"] if isinstance(row, dict) and isinstance(row.get("id"), str) else line
                found.setdefault(key, []).append(line)
            return {key: tuple(value) for key, value in found.items()}

        before, mine, other = (rows(text) for text in texts[:3])
        want, conflicts = Counter(), []
        for key in sorted(before.keys() | mine.keys() | other.keys()):
            if (value := merged_side(*(side.get(key, ()) for side in (before, mine, other)))) is None:
                conflicts.append(key)
            else:
                want.update(value)
        if conflicts:
            return (f"its parents change the rows of {listed(conflicts)} differently from their merge base, or one "
                    "removes a row the other changes")
        have, kind = Counter(texts[3].split("\n")), "lines"
    else:
        entries = [[line for line in text.split("\n") if line.strip(GIT_SPACE)] for text in texts]
        before, mine, other = (Counter(side) for side in entries[:3])
        want, conflicts = Counter(), []
        for line in sorted(before.keys() | mine.keys() | other.keys()):
            if (count := merged_side(before[line], mine[line], other[line])) is None:
                conflicts.append(line)
            elif count:
                want[line] = count
        if conflicts:
            return f"its parents change the entries {listed(conflicts)} differently from their merge base"
        have, kind = Counter(entries[3]), "entries"
        if have == want:
            for name, side in (("first", entries[1]), ("second", entries[2])):
                kept = set(side) & set(want)
                if [line for line in entries[3] if line in kept] != [line for line in side if line in kept]:
                    return f"it does not keep the order its {name} parent gives its entries"
    if have != want:
        return (f"its {kind} are not the three-way merge of its parents' from their merge base, each as many times: "
                f"it lacks {sum((want - have).values())} and has {sum((have - want).values())} more")
    return None


def released_count(links: "LinkPlan") -> int:
    """How many declarations *links* releases: one released for two planned pages gets one page, so counts once."""
    return len({name for item in links.released for name in item.names})


def split_conflicts(head: str, commit: str, released: list[Released]) -> list[str]:
    """The article ids of the pages of *released* whose row a split pull request made on *head* cannot change without
    a merge conflict with the batch *commit*, made on *head* too: the pull request's refresh after the batch merges
    then conflicts. Since the cutover, a row is a file of its own, which conflicts only with a batch that changes or
    deletes that file: those whose row's file *head* has and *commit* changes (changed_between), no row read. Before
    it, git took changes to neighbouring lines of a links file as one conflict, and the sync wrote a new page's row
    right beside the page's own: each is tried as `git merge-tree` merges a local commit that changes only the page's
    row on *head*, in its file, as linking the page does, with *commit*."""
    if not legacy(head):
        files = {item.article: fragments.link_path(item.article, vault()) for item in released
                 if ARTICLE.fullmatch(item.article)}
        changed = set(changed_between(head, commit, relocations=False)) & set(files.values())
        kept = tree_files(head, *sorted(changed)) if changed else set()
        return [item.article for item in released if files.get(item.article) in kept]
    found = []
    rows = article_rows(head)
    for item in released:
        located = rows.get(item.article, [])
        if len(located) != 1:
            continue
        # The row's file in *head*'s own folder: the trial commit is *head*'s tree with that file changed, so its path
        # is the one *head* has, whatever the checkout's folder (a batch from before the move to graph/, verified after).
        path = graph_folder.rebase(located[0][0], graph_folder.at(head, run=git))
        # Lines as the sync reads them, at CR LF, LF or a bare CR, each separator kept so the file is unchanged but for
        # the page's row.
        lines = re.split(rb"(\r\n|\n|\r)", blob(head, path, raw=True) or b"")
        at = [number for number in range(0, len(lines), 2)
              if lines[number].strip() and identified(lines[number]) == item.article]
        if len(at) != 1:
            continue
        lines[at[0]] = lines[at[0]] + b" "
        edited = git("hash-object", "-w", "--stdin", data=b"".join(lines)).decode().strip()
        trial = local_commit(tree_with(head, {path: edited}), [head], f"A change to the row of {item.article}")
        result = merge_run(trial, commit)
        if result.returncode == 1:
            found.append(item.article)
        elif result.returncode:
            raise RunnerError(f"git merge-tree could not try the split of {item.article} (exit {result.returncode}: "
                              f"{result.stderr.decode('utf-8', 'replace').strip()}): git itself failed. Run the tool "
                              f"with a working git {'.'.join(map(str, GIT_MINIMUM))} or later")
    return found


def identified(line: bytes) -> str | None:
    """The article id of the row a links file's *line* holds, or None."""
    try:
        row = json.loads(line)
    except ValueError:
        return None
    return row.get("id") if isinstance(row, dict) and isinstance(row.get("id"), str) else None


def bodies_with(base: str, head: str, bodies: dict[int, str], path: Path | None) -> dict[int, str]:
    """*bodies* with the descriptions of the pull requests merged after *base*, up to *head*, that it lacks: none when
    the file *path* gave them, as read_bodies reads it whole, and else fetched with gh (fetch_bodies)."""
    if path:
        return bodies
    missing = [(number, commit) for number, commit in merged_pull_requests(base, head) if number not in bodies]
    return {**fetch_bodies(missing), **bodies} if missing else bodies


def earlier_gaps(base: str, head: str, bodies: dict[int, str]) -> list[tuple[int, list[int]]]:
    """The pull requests merged in the range of each batch merged into *head* whose range reaches past *base* that
    *bodies* has no description for, by the number of the pull request that merged that batch: what earlier_left would
    need from a `--bodies` file, to warn before the sync."""
    gaps = []
    for number, _, earlier_base, through in merged_batches(head, base):
        if through != base and is_ancestor(base, through):
            if missing := [pull for pull, _ in merged_pull_requests(earlier_base, through) if pull not in bodies]:
                gaps.append((number, missing))
    return gaps


def earlier_left(base: str, head: str, links: LinkPlan, bodies: dict[int, str],
                 path: Path | None = None) -> tuple[dict[str, tuple[int, str]], list[str]]:
    """The planned pages that a batch from *base* up to *head* leaves for an editor (*links*, LinkPlan.left) and that a
    batch merged into *head* before it left the same way, each with the number of the pull request that merged the
    earliest such batch and that batch's commit. A page counts only when that batch left it for the same reason,
    withholding the same declarations, and every pull request whose `Graph:` line names it from *base* to *head*
    named it in that batch's range too, so that the batch's description listed it with that reason; never a page this
    batch releases declarations for (LinkPlan.released), whose line stays. Each earlier batch whose range reaches
    past *base* is recomputed as verify recomputes it: its link plan from its own base up to the commit it brought
    the graph up to, with the taxonomy it wrote and its own `Graph-sync-release:` and `Graph-sync-held:` trailers, from
    the descriptions of
    the pull requests its range merged (bodies_with), every one of which must be known: a batch one of whose
    descriptions the file *path* lacks, or, fetched, is still not known, counts no page, which a note says, as verify
    then counts none either. Nor does a batch count a page whose article id
    a description of its range that graph_claims leaves out now, edited after its merge or with no rendering, gives
    on a `Graph:` line in any case, as the batch may have read that description when it was made; a note names such
    pages. A batch that cannot be recomputed counts no page either. The notes say which batches counted no page, and
    why."""
    released = {item.article for item in links.released}
    pending = {article: (page, why, tuple(names)) for article, page, why, names in links.left
               if article not in released}
    if not pending:
        return {}, []
    claims, _ = graph_claims(base, head, bodies)
    found: dict[str, tuple[int, str]] = {}
    notes: list[str] = []
    for number, commit, earlier_base, through in merged_batches(head, base):
        # A batch that ended at or before *base* covered none of the pull requests from it.
        if not pending or through == base or not is_ancestor(base, through):
            continue
        covered = bodies_with(earlier_base, through, bodies, path)
        merged = [pull for pull, _ in merged_pull_requests(earlier_base, through)]
        if missing := [pull for pull in merged if pull not in covered]:
            notes.append(f"the batch merged in #{number} counts no page: the descriptions of {numbered(missing)} "
                         "are not known")
            continue
        try:
            if not (taxonomy := taxonomy_at(commit)):
                raise ValueError(f"{commit} holds no taxonomy")
            message = git("log", "-1", "--format=%B", commit).decode("utf-8", "replace")
            held = held_trailers(message)
            plan = link_plan(earlier_base, through, covered, taxonomy, (lean_index(earlier_base), lean_index(through)),
                             frozenset(held))
            if plan.held != held:
                raise BatchError(f"its {HELD_TRAILER} trailers are not the held pages of its link plan")
            plan = release_plan(plan, release_trailers(message), earlier_base, through,
                                f"the {RELEASE_TRAILER} trailer of the batch merged in #{number}")
        except (BatchError, ValueError) as error:
            notes.append(f"the batch merged in #{number} counts no page: it cannot be recomputed: {error}")
            continue
        # A description left out now may have counted when that batch was made: no page its `Graph:` lines name counts.
        doubtful = {article for pull in merged
                    if getattr(covered[pull], "edited", False) or getattr(covered[pull], "html", None) is None
                    for value in place_lines(covered[pull], ANY_CASE_GRAPH) for article in ARTICLE.findall(value)}
        earlier_claims, _ = graph_claims(earlier_base, through, covered)
        left = {article: (page, why, tuple(names)) for article, page, why, names in plan.left}
        same = [article for article in pending if left.get(article) == pending[article]
                and set(claims.get(article, [])) <= set(earlier_claims.get(article, []))]
        if kept := sorted(article for article in same if article in doubtful):
            notes.append(f"the batch merged in #{number} counts none of {', '.join(kept)}, which it left the same "
                         "way: a description of its range that is left out now names them on a `Graph:` line")
        for article in same:
            if article not in doubtful:
                found[article] = (number, commit)
                del pending[article]
    return found, notes


def link_edits(head: str, links: list[Link]) -> dict[str, bytes]:
    """What the files a batch's *links* change hold then, by their path from the repository's root: each page's row,
    its own file, as linked_row wrote it, in the bytes every writer writes (fragments.link_bytes); and each page without
    its own `## Depends on` and `## Proof depends on` (sync_wiki.without_sections), which `sync_wiki.py lean-facts`
    writes from the Lean for a linked page, its other text kept. BatchError for a row in a file other than its own, as a
    links file from before the cutover holds rows: make and verify link pages only after it."""
    texts: dict[str, bytes] = {}
    for link in links:
        page = roadmap_path(link.page)
        text = blob(head, page).decode("utf-8")
        if sync.has_lean_sections(text):
            texts[page] = sync.without_sections(text, sync.LEAN_SECTIONS).encode("utf-8")
        name, data = fragments.link_bytes(link.row)
        if link.links_file != f"{links_folder()}/{name}":
            raise BatchError(f"{link.links_file} holds the row of {link.article}, whose own file is "
                             f"{links_folder()}/{name}")
        texts[link.links_file] = data
    return texts


def local_commit(tree: str, parents: list[str], message: str) -> str:
    """A commit of *tree* on *parents*, made only to compare with (LOCAL_IDENTITY)."""
    command = ["git", "-C", str(wiki.ROOT), "commit-tree", tree, *(part for parent in parents for part in ("-p", parent)),
               "-m", message]
    return subprocess.run(command, env={**os.environ, **LOCAL_IDENTITY}, capture_output=True, check=True,
                          text=True).stdout.strip()


def synthetic_base(base: str, head: str, blobs: dict[str, str | None]) -> str:
    """A commit that has *head*'s tree, but the Lean sources of *base* and the files *blobs* gives, by path and blob,
    None for a file it takes away: the placements the batch writes and drops, and the pages and rows its links change
    (link_edits), each with the mode *head* gives it. The scoped sync run from it takes every Lean change from *base* to
    *head* as its own, on *head*'s wiki as the batch edits it before the sync, read with the taxonomy the batch writes.
    It is a local commit, never pushed. It is in *head*'s own layout, the paths of *blobs* moved into *head*'s folder
    (in_own_folder): verify runs the scoped check of a batch with that batch's own scripts, on its own tree."""
    placed = in_own_folder(head, blobs)
    blobs = {placed(path): sha for path, sha in blobs.items()}
    with tempfile.TemporaryDirectory(prefix="atlas-batch-index-") as folder:
        environment = {**os.environ, "GIT_INDEX_FILE": str(Path(folder) / "index")}

        def run(*args: str, data: bytes | None = None) -> bytes:
            return subprocess.run(["git", "-C", str(wiki.ROOT), *args], input=data, env=environment,
                                  capture_output=True, check=True).stdout

        run("read-tree", head)
        raw = run("diff", "--raw", "--no-renames", "-z", "--no-abbrev", base, head, "--").split(b"\0")
        entries = []
        for meta, path in zip(raw[0::2], raw[1::2]):
            name = os.fsdecode(path)
            if not meta.startswith(b":") or not sync.lean_source(name):
                continue
            mode, _, sha = meta[1:].decode("ascii").split(" ")[:3]
            entries.append(f"{mode} {sha}\t{name}" if mode != "000000" else f"0 {'0' * 40}\t{name}")
        if entries:
            run("update-index", "-z", "--index-info", data="".join(f"{entry}\0" for entry in entries).encode())
        for path, sha in sorted(blobs.items()):
            if sha is None:
                run("update-index", "--force-remove", "--", path)
                continue
            mode = run("ls-files", "-s", "-z", "--", f":(literal){path}").split(b" ", 1)[0].decode() or "100644"
            run("update-index", "--add", "--cacheinfo", f"{mode},{sha},{path}")
        tree = run("write-tree").decode().strip()
    return local_commit(tree, [head], f"The tree of {head} with the Lean of {base}")


def run_sync(root: Path, base: str, report: Path, check: bool, withheld: list[str] = ()) -> tuple[int, str]:
    """Run *root*'s copy of `sync_wiki.py declarations --base BASE` (with --check when *check*), withholding the
    declarations *withheld* (LinkPlan.withheld), its output kept. A checkout from before scripts/ was regrouped by
    mechanism, such as an earlier batch's, has its copy at scripts/sync_wiki.py."""
    script = root / "scripts" / "graph" / "sync_wiki.py"
    if not script.is_file():
        script = root / "scripts" / "sync_wiki.py"
    command = [sys.executable, str(script), "declarations", "--base", base,
               "--report", str(report)] + (["--check"] if check else []) + [f"--withhold={name}" for name in withheld]
    result = subprocess.run(command, cwd=root, capture_output=True, text=True)
    return result.returncode, result.stdout + result.stderr


def checked_sync(root: Path, base: str, report: Path, withheld: list[str] = ()) -> tuple[dict, str]:
    """Run *root*'s scoped check from *base* (run_sync), withholding *withheld*, and return its report and output. The
    report must be this run's: *report* is removed first, so a run that stops before writing one, as on a git error, is
    refused rather than read from an earlier run; and the exit status must agree with it, 0 in step and 1 not.
    BatchError otherwise."""
    report.unlink(missing_ok=True)
    status, output = run_sync(root, base, report, check=True, withheld=withheld)
    try:
        data = json.loads(report.read_text()) if report.is_file() else None
    except ValueError:
        data = None
    if not isinstance(data, dict) or status != (0 if data.get("in_step") is True else 1):
        raise BatchError(f"the scoped check stopped (exit {status}) without a report that agrees with it. Its "
                         "output:\n" + output)
    return data, output


def report_sections(output: str) -> dict[str, list[str]]:
    """The items the sync's printed report lists under each of its sections (sync_wiki.REPORT), by kind."""
    titles = {f"{title}: ": kind for kind, title in sync.REPORT}
    found: dict[str, list[str]] = {}
    current = None
    for line in output.splitlines():
        if line.startswith("  ") and current is not None:
            found[current].append(line[2:])
            continue
        current = next((kind for title, kind in titles.items() if line.startswith(title)
                        and line[len(title):].strip().isdigit()), None)
        if current is not None:
            found.setdefault(current, [])
    return found


def status_paths() -> list[str]:
    """What the working tree and the index change from HEAD, untracked files included, by path."""
    found = git("status", "--porcelain=v1", "-z", "--untracked-files=all", "--ignore-submodules=none").split(b"\0")
    paths, skip = [], False
    for record in found:
        if skip:
            skip = False
            continue
        if record:
            paths.append(os.fsdecode(record[3:]))
            skip = record[:1] in (b"R", b"C")
    return sorted(paths)


def bodies_for(base: str, head: str, path: Path | None, checked: str | None = None) -> dict[int, str]:
    """The descriptions of the pull requests merged after *base* up to *head*, from *path* (read_bodies) or GitHub,
    each one the list of *checked* withholds (withheld_pulls) withheld, with why: *checked* is the main being checked,
    *head* by default, which verify gives as its own, so that a pull request withheld after the batch was made counts
    for nothing in it either."""
    bodies = read_bodies(path) if path else fetch_bodies(merged_pull_requests(base, head))
    for number, why in withheld_pulls(checked or head).items():
        bodies[number] = body("", withheld=True)
        bodies[number].why = f"{RESOLVED_PATH} withholds it: {why}"
    return bodies


def page_title(text: str) -> str | None:
    """A page's title as Autoform reads it: its first level-1 heading outside its front matter, code and comments."""
    from autoform_cli.graph import _parse_frontmatter
    from autoform_cli.ui.titles import _first_h1

    lines = text.splitlines()
    _, start, _ = _parse_frontmatter("page", lines)
    return _first_h1("\n".join(lines[start:]))


def math_findings(text: str) -> tuple[list[str], list[str]]:
    """What the site shows of math on the page whose Markdown is *text*: the page as Autoform publishes it
    (sync_wiki.published), rendered with the site's Markdown (sync_wiki.renderer) and read as the site's own check reads
    the built page (page_markup's PageParser), outside code and math: for each run of text that holds a math
    delimiter that does not pair, as that check finds it (unpaired_delimiters), which fails the site's build, and for
    each other that holds a math span that opens or closes on a space (SPACED_MATH, or SPACED_OPEN when the `$` that
    would close it opens the math that follows), which the site shows as typed, the start of that run, as the check
    shows it. Of a page Autoform publishes as typed, math and all, only its title (page_title), which Autoform still
    typesets."""
    if "$" not in text:
        return [], []
    if (shown := sync.published(text)) is None:
        title = page_title(text)
        if title is None or "$" not in title or (shown := sync.published(f"# {title}\n")) is None:
            return [], []
    parser = page_markup.PageParser()
    parser.feed(sync.renderer().reset().convert(shown))
    parser.close()
    unpaired = parser.unpaired_delimiters()
    # The page's runs of text, as the check joins them.
    runs: list[object] = []
    for item in parser.flow:
        if isinstance(item, str) and runs and isinstance(runs[-1], str):
            runs[-1] += item
        else:
            runs.append(item)
    spaced = [shown for at, run in enumerate(runs) if isinstance(run, str)
              and (SPACED_MATH.search(plain := page_markup.ESCAPED.sub(page_markup.LITERAL_DOLLAR, run))
                   or at + 1 < len(runs) and runs[at + 1] is None and SPACED_OPEN.search(plain))
              and (shown := " ".join(run.replace(page_markup.LITERAL_DOLLAR, "$").split())[:120]) not in unpaired]
    return unpaired, spaced


def math_issues(head: str, commit: str, index=None) -> tuple[list[str], list[str]]:
    """What math_findings finds on the pages *commit* (a commit or a tree) adds or changes since *head*, but what the
    page had on *head* already: the math delimiters that do not pair, which fail the site's build, and the other math
    spans that open or close on a space, which the site shows as typed. Each with its page and, for a page whose row
    credits a declaration, that declaration, whose docstring the page's text is, and its file and line in *index*,
    *head*'s Lean index (read if not given)."""
    refused: list[str] = []
    doubtful: list[str] = []
    credited: dict[str, str] | None = None
    # Only a page with a `$` can have either, read in one go with what it was on *head*.
    pages = sorted(set(changed_between(head, commit)) & files_holding(commit, "$", roadmap_path()))
    pages = [path for path in pages if path.endswith(".md")]
    texts = blobs([f"{rev}:{path}" for path in pages for rev in (commit, head)])
    for path in pages:
        data, before = texts[f"{commit}:{path}"], texts[f"{head}:{path}"]
        if data is None:
            continue
        old = math_findings(before.decode("utf-8", "replace")) if before is not None else ([], [])
        for found, had, kept in zip(math_findings(data.decode("utf-8", "replace")), old, (refused, doubtful)):
            left = Counter(had)
            for text in found:
                if left[text]:
                    left[text] -= 1
                    continue
                if credited is None:
                    credited = {}
                    for entries in article_rows(commit).values():
                        for _, row in entries:
                            try:
                                if name := sync.lean_name(row):
                                    credited[sync.page_name(row)] = name
                            except (ValueError, TypeError, AttributeError, KeyError):
                                continue
                page = path.removeprefix(roadmap_path())
                where = ", a page that states no declaration: its titles come from docstrings and `Place:` lines"
                if name := credited.get(page):
                    index = index or lean_index(head)
                    declaration = index.declarations.get(name)
                    where = (f", the docstring of `{name}`, " + (f"declared at {declaration.path.as_posix()}:"
                                                                f"{declaration.line}" if declaration else
                                                                "which the Lean index lacks"))
                kept.append(f"`{page}`{where}: “{text}”")
    return refused, doubtful


def math_problem(found: list[str]) -> str:
    """What math_issues found that fails the site's build, and how to fix it."""
    shown = "; ".join(found[:10]) + ("; …" if len(found) > 10 else "")
    many = len(found) != 1
    return (f"the site's check would refuse the batch's pages: {len(found)} math delimiter{'s' * many} on them "
            f"{'do' if many else 'does'} not pair, leaving `$` in the text ({shown}). Fix each docstring on main, in a "
            "Lean pull request, with no space just inside the `$` signs of a math span (`$\\Psi$ =`, not "
            "`$\\Psi = $`) and a `$` that is no delimiter in code, and make the batch after it")


def math_warning(found: list[str]) -> str:
    """What math_issues found that the site shows as typed, and how to fix it."""
    shown = "; ".join(found[:10]) + ("; …" if len(found) > 10 else "")
    many = len(found) != 1
    return (f"warning: {len(found)} math span{'s' * many} on the batch's pages open{'' if many else 's'} or "
            f"close{'' if many else 's'} on a space, so the site shows {'them' if many else 'it'} as typed, `$` signs "
            f"and all, though its check lets {'them' if many else 'it'} pass ({shown}). Fix each docstring on main, in "
            "a Lean pull request: `$G$ =`, not `$G = $`, or put a `$` that is no delimiter in code")


def message_for(base: str, head: str, plan: PlacementPlan, report: dict, links: LinkPlan | None = None) -> str:
    """The batch commit's message, with the trailers that name its base and the commit it brings the graph up to."""
    linked = f"; {len(links.links)} planned pages linked" if links and links.links else ""
    released = (f"; {released_count(links)} withheld declarations released for "
                f"{len(links.released)} planned pages an editor splits" if links and links.released else "")
    released += f"; {len(links.held)} planned pages on a hold list left unlinked" if links and links.held else ""
    summary = (f"Pages for the {len(report.get('missing', []))} documented declarations that the Lean merged into main "
               f"after {base[:12]}, up to {head[:12]}, left without one; {len(plan.added)} modules placed and "
               f"{len(plan.dropped)} placements of modules that no longer exist dropped{linked}{released}. Made by "
               "scripts/graph/graph_batch.py make.")
    return "\n".join([f"{SUBJECT}{head[:12]}", "", textwrap.fill(summary, 72), "", f"{BASE_TRAILER}: {base}",
                      f"{THROUGH_TRAILER}: {head}",
                      *(f"{RELEASE_TRAILER}: {value}" for value in (release_values(links) if links else [])),
                      *(f"{HELD_TRAILER}: {article}" for article in (links.held if links else [])),
                      *(f"{WITHHELD_TRAILER}: {name}" for name in (links.requested if links else [])), ""])


def make(options) -> int:
    head = commit_of("HEAD")
    if legacy(head):
        raise BatchError(f"{head} holds the graph's data in the legacy layout, from before the cutover to a file an "
                         "entity (scripts/graph/fragments.py), which make no longer writes: make the batch on a main "
                         "after the cutover")
    if left := status_paths():
        raise BatchError(f"make needs a clean checkout of main; it has changes: {', '.join(left[:5])}. Commit or "
                         "remove them, or make the batch in a fresh checkout")
    start = next_start(head, last_batch(head))
    if options.base:
        base = commit_of(options.base)
        if start is not None and not is_ancestor(base, start[0]):
            raise BatchError(f"{base} is after {start[0]}, {start[1]}: a batch from it would skip the Lean merged in "
                             "between")
    elif start is not None:
        base = start[0]
    else:
        raise BatchError("no batch on this branch yet: give the first batch's base with --base")
    if base == head or base not in mainline(head):
        raise BatchError(f"{base} is not an older commit of this branch's first-parent history")
    print(f"Batch from {base} up to {head}.", flush=True)
    use_merged(options.merged, base, head, options.bodies)
    bodies = bodies_for(base, head, options.bodies)
    merged_bodies(options.bodies, bodies, base, head)
    if options.bodies:
        # What earlier_left needs from the file only once the description proves too long, which is after the sync.
        for number, missing in earlier_gaps(base, head, bodies):
            print(f"warning: {options.bodies} has no description for {numbered(missing)}, merged in the range of the "
                  f"batch merged in #{number}: should the description be too long to list every planned page left for "
                  "an editor, that batch counts no page in it; add them to the file as gh gives them, with their "
                  "rendering, for it to count them", file=sys.stderr, flush=True)
    indexes = (lean_index(base), lean_index(head))
    plan = placement_plan(base, head, bodies, indexes)
    added, dropped = plan.edits()
    taxonomy = placed(taxonomy_at(head), added, dropped)
    # The folders the placements name, as the sync will read them in this checkout (one a sparse checkout leaves out is
    # none), checked before anything is written.
    if missing := sync.missing_named_folders(taxonomy):
        raise BatchError("; ".join(missing))
    # The planned pages the merged pull requests' `Graph:` lines name, linked before the sync, which then gives their
    # declarations no second page; and the releases, checked before anything is written.
    held = read_held(options.held) if options.held else frozenset()
    links = release_plan(link_plan(base, head, bodies, taxonomy, indexes, held), options.release, base, head)
    if options.held:
        print(f"On the hold list, so left unlinked: {len(links.held)} planned pages that `Graph:` lines name"
              + (f": {', '.join(links.held)}" if links.held else "")
              + f"; {len(held) - len(links.held)} ids of the list name no planned page this batch's pull requests "
              "name, and change nothing.", flush=True)
    if links.released:
        print("Released for the planned pages an editor splits, so given pages: "
              + "; ".join(f"{item.article} (#{item.number}, linked to {item.stating}): {', '.join(item.names)}"
                          for item in links.released)
              + ". Before the batch is queued, confirm that each of "
              + ", ".join(f"#{item.number}" for item in links.released)
              + " is open and approved, as make cannot tell.", flush=True)
    if links.withheld:
        print(f"Withheld, so with no page, as they may state a planned page left for an editor: "
              f"{', '.join(links.withheld)}", flush=True)
    if options.withhold:
        links.requested = read_withhold(options.withhold)
        if problem := request_problem(links.requested, links, indexes[1]):
            raise BatchError(f"the withhold list {options.withhold} cannot be applied: {problem}; nothing is written")
        print(f"Withheld by request, so with no page: {', '.join(links.requested)}", flush=True)
    placements = write_placements(added, dropped, wiki.ROOT, vault())
    edits = link_edits(head, links.links)
    for path, data in edits.items():
        (wiki.ROOT / path).write_bytes(data)
    # The files the batch writes before the sync, each with its blob, or None for a placement it drops.
    written = {path: git("hash-object", "-w", "--", path).decode().strip() if (wiki.ROOT / path).is_file() else None
               for path in [*placements, *edits]}
    synthetic = synthetic_base(base, head, written)
    with tempfile.TemporaryDirectory(prefix="atlas-batch-report-") as folder:
        report_path = Path(folder) / "report.json"
        status, output = run_sync(wiki.ROOT, synthetic, report_path, check=False, withheld=links.unpaged)
        report = json.loads(report_path.read_text()) if report_path.is_file() else {}
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    restore = f"`git reset --hard` and `git clean -fd {vault()}` restore the checkout"
    if status:
        raise BatchError(f"the sync stopped, and nothing is committed; {restore}. When it stops on what main already "
                         "carries, fix that on main first: every batch from here would stop the same way")
    if stale := sorted(set(links.requested) - set(report.get("withheld") or [])):
        raise BatchError(f"the withhold list {options.withhold} names {', '.join(stale[:10])}, which the batch would "
                         "give no new page anyway: a page stands for it already, it is not documented, or no Lean the "
                         f"batch covers declares it; nothing is committed, and {restore}")
    changed = status_paths()
    if stray := [path for path in changed if not batch_path(path)]:
        raise BatchError(f"the run changed files a batch never changes: {', '.join(stray)}; nothing is committed, and "
                         f"{restore}")
    if not changed:
        print("Nothing to sync: the graph is in step with the Lean merged up to here.")
        for note in (plan.notes + [f"{module} gets no pages: its folder has no subject" for module in plan.subjectless]
                     + links.notes + [f"{article} ({page}) is left for an editor: {why}"
                                      for article, page, why, _ in links.left]):
            print(f"note: {note}")
        return 0
    # Every file the run changed is a batch's, so in the wiki's folder.
    git("add", "-A", "--", vault())
    # The site's check, on the pages the batch writes, before the batch is committed.
    staged = local_commit(git("write-tree").decode().strip(), [head], f"The batch on {head}, staged")
    refused, doubtful = math_issues(head, staged, indexes[1])
    if refused:
        raise BatchError(f"{math_problem(refused)}; nothing is committed, and {restore}")
    if doubtful:
        sys.stdout.flush()
        print(math_warning(doubtful), file=sys.stderr, flush=True)
    git("commit", "-q", "--no-verify", "-F", "-", data=message_for(base, head, plan, report, links).encode())
    commit = commit_of("HEAD")
    print(f"Committed the batch as {commit}.", flush=True)
    folders = overfull_folders(head, commit)
    levels = overwide_levels(head, commit)
    try:
        rebase = split_conflicts(head, commit, links.released)
    except (BatchError, sync.GitError, subprocess.CalledProcessError) as error:
        raise BatchError(f"trying each split pull request's merge with the batch failed: {error}; `git reset --hard "
                         "HEAD^` takes the commit away") from None
    text = describe(commit, base, head, plan, report, report_sections(output), links, folders=folders, levels=levels,
                    rebase=rebase)
    if too_long(text) and links.left:
        # Past the bound with every list at its shortest: the pages an earlier batch left the same way are counted.
        try:
            links.earlier, notes = earlier_left(base, head, links, bodies, options.bodies)
        except (BatchError, sync.GitError, subprocess.CalledProcessError) as error:
            raise BatchError(f"finding the planned pages earlier batches left failed: {error}; "
                             "`git reset --hard HEAD^` takes the commit away") from None
        sys.stdout.flush()
        for note in notes:
            print(f"note: {note}", file=sys.stderr, flush=True)
        text = describe(commit, base, head, plan, report, report_sections(output), links, folders=folders,
                        levels=levels, rebase=rebase)
        if too_long(text):
            # Past the bound even so: every page left for an editor by its id, on a line for each kind of reason.
            links.compact = True
            text = describe(commit, base, head, plan, report, report_sections(output), links, folders=folders,
                            levels=levels, rebase=rebase)
    if problem := body_problem(text):
        raise BatchError(f"{problem}; `git reset --hard HEAD^` takes the commit away")
    try:
        verify_commit(commit, bodies, plan=plan, links=links)
    except BatchError as error:
        raise BatchError(f"{error}\nThe batch does not check: `git reset --hard HEAD^` takes the commit away") from None
    if options.body:
        options.body.write_text(text, encoding="utf-8")
    if folders:
        print(f"The batch takes {len(folders)} folders past autoform audit's size limit, or adds to them while they "
              "are past it already: the description gives them for an editor.")
    if levels:
        print(f"The batch leaves {len(levels)} levels of the project map wider than it shows at one level: the "
              "description gives them for an editor.")
    for item in links.released:
        if item.article in rebase:
            sys.stdout.flush()
            print(f"warning: #{item.number}'s refresh after this batch merges will conflict with the batch in the row "
                  f"of {item.article}, which #{item.number} changes to link the page", file=sys.stderr, flush=True)
    if text.left_form == "compact":
        print(f"The description gives the {len(links.left)} planned pages left for an editor by their article ids, on "
              "a line for each kind of reason, to stay within GitHub's limit: `verify` prints them in full.")
    elif text.left_form == "counted":
        print(f"The description counts {len(links.earlier)} planned pages that earlier batches left for an editor the "
              "same way under those batches, to stay within GitHub's limit: `verify` prints them.")
    if text != describe(commit, base, head, plan, report, report_sections(output), links, full=True, folders=folders,
                        levels=levels, rebase=rebase):
        print(f"The description gives its longest lists in short form, to stay within GitHub's limit ({size(text)} "
              "bytes): `verify` prints them in full.")
    return 0


@dataclass
class Verdict:
    base: str
    through: str
    plan: PlacementPlan
    # The report and the items for an editor of the sync as make runs it (run_sync, report_sections), when verify
    # recomputes what the batch does; None otherwise.
    made: tuple[dict, dict[str, list[str]]] | None = None
    links: LinkPlan = field(default_factory=LinkPlan)


def checked_history(head: str, base: str, through: str) -> None:
    """Check main's history, whose tip is *head*, for the batch from *base* up to *through*, as verify reads it
    (verify_commit): every batch, refresh or trailing merge merged since the batch was made, as base and make read
    them: one whose re-check fails stops verify too, unless its merge is listed as resolved (merged_batch), and so does
    a malformed list. The list is this main's for the merges before the batch's through as well, as base and make read
    it. And the batch starts no later than where the last batch before it ended, or a newer state of main its list
    records as synced (next_start). BatchError otherwise."""
    resolved_merges(head)
    for merged in batch_heads(head, through):
        merged_batch(merged, head)
    start = next_start(through, last_batch(through, checked=head), checked=head)
    if start is not None and not is_ancestor(base, start[0]):
        raise BatchError(f"the batch starts at {base}, after {start[0]}, {start[1]}: it skips the Lean merged in "
                         "between")


def made_after(commit: str, through: str) -> None:
    """BatchError, saying to make a new batch, when the batch *commit* was made on *through* before the cutover
    (legacy): verify checks only a batch made after it, whose files are those of the layout main has since
    (TAXONOMY_PATH)."""
    if legacy(through):
        raise BatchError(f"{commit} is a batch made before the cutover to a file an entity "
                         f"(scripts/graph/fragments.py), on {through}: it changes the files of the legacy layout, "
                         "which main no longer has, and verify checks only a batch made after the cutover", NEW_BATCH)


def merge_to_check(commit: str, through: str, onto: str | None) -> str | None:
    """The merge the scoped check reads (merge_in_step) for the batch *commit*, made on *through*, from a newer main
    *onto*: a local commit of the batch merged into *onto*, as the merge queue would merge it; None with no such main.
    Git must merge it cleanly: each placement and row is a file of its own (TAXONOMY_PATH), so that a file git cannot
    merge is one entity both sides change, a real conflict, which no refresh or rule resolves. Each such file names its
    entity on its one line (fragments.py), so that git's rename detection, should it pair the file of one entity a side
    drops with another's it adds, finds that line changed on both sides, a conflict too, and carries no change of one
    entity onto another. BatchError, saying to make a new batch, for any such file, and for an *onto* that holds the
    graph's data in the legacy layout."""
    if onto is None or onto == through:
        return None
    if legacy(onto):
        raise BatchError(f"{onto} holds the graph's data in the legacy layout, from before the cutover, into which the "
                         f"batch {commit}, made after it, does not merge", NEW_BATCH)
    clean, tree, conflicted = merge_tree(onto, commit)
    if not clean:
        raise BatchError(f"the batch {commit} no longer merges cleanly into {onto}: git cannot merge "
                         + ", ".join(conflicted[:10]) + (", …" if len(conflicted) > 10 else "")
                         + ", each a file both sides change, a real conflict", NEW_BATCH)
    if not leaves_main_retired(tree, onto):
        raise BatchError(f"merged into {onto}, {commit} holds {RETIRED_PATH} otherwise than main, which dropped it "
                         "before: a merge leaves it as main has it", NEW_BATCH)
    return local_commit(tree, [onto, commit], f"The batch {commit} merged into {onto}")


def merge_in_step(tree: Path, merged: str, since: str, report: Path) -> None:
    """Check out *merged* (merge_to_check) in the worktree *tree* and run its scoped check from the commit of main
    *since* (checked_sync): BatchError unless it finds nothing the merge breaks."""
    subprocess.run(["git", "-C", str(tree), "checkout", "-q", "--detach", merged], check=True, capture_output=True)
    try:
        found, output = checked_sync(tree, since, report)
    except BatchError as error:
        raise BatchError(f"merged into {since}, the batch could not be checked: {error}") from None
    if found.get("in_step") is not True:
        raise BatchError(f"merged into {since}, the batch breaks what the scoped check reads: make a new batch from a "
                         "fresh main. Its output:\n" + output)


def verify_commit(commit: str, bodies: dict[int, str], plan: PlacementPlan | None = None,
                  links: LinkPlan | None = None, onto: str | None = None, recompute: bool = False) -> Verdict:
    """Check that *commit* is a batch on the first-parent history of the checkout's HEAD (batch_of), made after the
    cutover (made_after), that it starts no later than where the last batch before it ended, and that it is exactly what
    make writes (see the module docstring): its placements' files are main's, with those the placement plan writes, in
    the bytes every writer writes (fragments.placement_bytes), and without those it drops; and its wiki is what the
    scoped sync writes once the planned pages of the link plan are linked (link_plan, link_edits), leaving unlinked
    those its `Graph-sync-held:` trailers hold, which must be exactly the held pages of its link plan, withholding the
    declarations it withholds but those its `Graph-sync-release:` trailers release (release_plan), which make's *links*
    must give exactly when make passes them; and, given a newer main *onto*, that the batch still merges into it cleanly
    (merge_to_check). The scoped check then finds nothing that the merge breaks, from that main, such as a second page
    for a declaration or a link to one main no longer has; BatchError otherwise. With *recompute*, also run the sync as
    make does, on the commit the batch was made on, for what the batch does (Verdict.made). A merged head after the
    batch's `Graph-sync-through:` commit whose message is a refresh's but that its re-check refuses stops it, as it
    stops base and make (merged_batch)."""
    head = commit_of("HEAD")
    found = batch_of(commit, head)
    if found is None:
        raise BatchError(f"{commit} is not a batch of this checkout's main: one commit, with make's message and its "
                         f"{BASE_TRAILER} and {THROUGH_TRAILER} trailers, on the commit the second names, both commits "
                         "on main's first-parent history, that changes only a batch's files. Run verify from an "
                         "up-to-date checkout of main")
    base, through = found
    made_after(commit, through)
    checked_history(head, base, through)
    indexes = (lean_index(base), lean_index(through)) if plan is None or links is None else None
    plan = plan or placement_plan(base, through, bodies, indexes)
    added, dropped = plan.edits()
    # The placements' files the batch changes, and those the plan writes, in their bytes, or drops.
    changes = placement_changes(through, commit)
    want = {fragments.placement_path(module, vault()): None for module in dropped}
    want.update({fragments.placement_path(module, vault()): fragments.placement_bytes(module, entry)
                 for module, entry in added.items()})
    paths = sorted(changes.keys() | want.keys())
    have = blobs([f"{commit}:{path}" for path in paths])
    if differ := [path for path in paths if path not in want or have[f"{commit}:{path}"] != want[path]]:
        raise BatchError("the batch's placements are not main's with the placement plan applied: the files of "
                         + ", ".join(fragments.placement_module(path, vault()) or path for path in differ[:10])
                         + " differ. If a merged pull request's description changed since make read it, make a new "
                         "batch")
    message = git("log", "-1", "--format=%B", commit).decode("utf-8", "replace")
    releases, held, requested = release_trailers(message), held_trailers(message), withheld_trailers(message)
    if requested != sorted(set(requested)):
        raise BatchError(f"the batch's {WITHHELD_TRAILER} trailers are not one a declaration, sorted by name")
    if links is not None and requested != links.requested:
        raise BatchError(f"the batch's {WITHHELD_TRAILER} trailers are not the declarations make withheld by request")
    if links is None:
        links = release_plan(link_plan(base, through, bodies, taxonomy_at(commit), indexes, frozenset(held)), releases,
                             base, through, f"its {RELEASE_TRAILER} trailer")
    elif sorted((release.article, release.number, release.stating, tuple(sorted(release.names)))
                for release in releases) != [(item.article, item.number, item.stating, item.names)
                                             for item in links.released]:
        raise BatchError(f"the batch's {RELEASE_TRAILER} trailers are not the releases make applied")
    if held != links.held:
        stray = sorted(set(held) - set(links.held))
        raise BatchError(f"the batch's {HELD_TRAILER} trailers are not the held pages of its link plan, one a page, in "
                         "the order of their ids"
                         + (f": no `Graph:` line of a pull request its range merged names {', '.join(stray)} as a "
                            "planned page" if stray else ""))
    if problem := request_problem(requested, links, indexes[1] if indexes else lean_index(through)):
        raise BatchError(f"the batch's {WITHHELD_TRAILER} trailers cannot be: {problem}")
    links.requested = requested
    edits = link_edits(through, links.links)
    written = {**changes, **{path: git("hash-object", "-w", "--stdin", data=data).decode().strip()
                             for path, data in edits.items()}}
    synthetic = synthetic_base(base, through, written)
    merged = merge_to_check(commit, through, onto)
    with tempfile.TemporaryDirectory(prefix="atlas-batch-verify-") as folder:
        tree = Path(folder) / "tree"
        git("worktree", "add", "-q", "--detach", str(tree), commit)
        try:
            report, output = checked_sync(tree, synthetic, Path(folder) / "batch-report.json", links.unpaged)
            if report.get("in_step") is not True or report.get("wiki_changes") not in ("sync", "none"):
                raise BatchError("the scoped check does not find the batch's wiki exactly the sync's, in step. Its "
                                 "output:\n" + output)
            if stale := sorted(set(links.requested) - set(report.get("withheld") or [])):
                raise BatchError(f"the batch's {WITHHELD_TRAILER} trailers name {', '.join(stale[:10])}, which the "
                                 "batch gives no new page anyway")
            if merged is not None:
                merge_in_step(tree, merged, onto, Path(folder) / "merge-report.json")
            made = None
            if recompute:
                subprocess.run(["git", "-C", str(tree), "checkout", "-q", "--detach", through], check=True,
                               capture_output=True)
                # What make writes before the sync, in *through*'s own folder, which the worktree has (in_own_folder),
                # whatever the checkout's: a batch from before the move keeps its own.
                write_placements(added, dropped, tree, own_folder(through))
                placed = in_own_folder(through, edits)
                for path, data in edits.items():
                    (tree / placed(path)).write_bytes(data)
                made_path = Path(folder) / "made-report.json"
                status, output = run_sync(tree, synthetic, made_path, check=False, withheld=links.unpaged)
                if status or not made_path.is_file():
                    raise BatchError(f"running the sync as make does stopped (exit {status}). Its output:\n" + output)
                made = (json.loads(made_path.read_text()), report_sections(output))
        finally:
            git("worktree", "remove", "--force", str(tree))
    print(f"{commit} is the batch from {base} up to {through}: its placements are main's with the placement plan "
          "applied, and its wiki is in step, exactly what the sync writes"
          + (f" once the {len(links.links)} planned pages of the link plan are linked" if links.links else "")
          + (f", withholding {len(links.withheld)} declarations" if links.withheld else "")
          + (f" and releasing {released_count(links)} for {len(links.released)} planned "
             f"pages an editor splits, as its {RELEASE_TRAILER} trailers say" if links.released else "")
          + (f", leaving {len(links.held)} planned pages on a hold list unlinked, as its {HELD_TRAILER} trailers say"
             if links.held else "")
          + (f", giving {len(links.requested)} declarations no page by request, as its {WITHHELD_TRAILER} trailers say"
             if links.requested else "") + "."
          + (f" It merges cleanly into {onto}, and the scoped check from {onto} finds nothing that the merge breaks."
             if merged is not None else ""))
    return Verdict(base, through, plan, made, links)


# The words a reason gives in code that are no page's own (reason_kind): the branch, and a kind.
FIXED_WORDS = frozenset({"main", "instance"})


def reason_kind(why: str) -> str:
    """*why*, the reason a page that a `Graph:` line names is left as it is, without what is that page's own, for
    describe's short form to count the pages by the kind of reason: the pages its own dependency sections link, what it
    names in code but FIXED_WORDS (a page, a declaration), and every number. No backtick stays, as in the full form."""
    why = re.sub(r"link \d+ page\(s\), such as `[^`]*`", "link other pages", why)
    why = re.sub(r"`([^`]*)`", lambda match: match.group(1) if match.group(1) in FIXED_WORDS else "…", why)
    return re.sub(r"\b\d+\b", "N", re.sub(r"#\d+(?:, #\d+)*", "#N", why)).replace("`", "")


# Short names for the reasons a planned page is left for an editor (link_plan), each found by a phrase that only its
# reason holds, for the short form of that list (describe). A reason may hold more than one, as one that several pull
# requests name says why its page is kept too; one that holds none is given by its kind (reason_kind).
LEFT_KINDS = (("does not choose between them", "several pull requests name it"),
              ("is a node still to expand", "a node still to expand"),
              ("back: relinking it", "it holds a declaration back"),
              ("records no kind", "it records no kind"),
              ("records the kind `instance`", "it records the kind instance"),
              ("its folder page does not list it", "its folder page does not list it"),
              ("its row holds more than", "its row holds more than its kind, counterparts and seed"),
              ("Autoform cannot read", "Autoform cannot read it"),
              ("own dependency sections link", "its own dependency sections link pages"),
              ("cannot drop its own dependency sections", "its dependency sections cannot be cut as Autoform reads them"),
              ("is gone or deprecated on `main` now", "a candidate is gone or deprecated"),
              ("documented declarations in its topic", "several candidates in its topic"),
              ("right in a field's folder", "it sits right in a field's folder"),
              ("only elsewhere", "its candidates are all outside its topic"),
              ("may also state another page", "its one candidate may state another page"),
              ("no row the batch can write credits", "no row the batch can write credits its candidate"),
              ("is on a hold list", "it is on a hold list"))


def left_reason(why: str) -> tuple[list[int], str]:
    """The pull requests that name a planned page left for an editor for *why* (outside code, *why* names them all, as
    link_plan gives every reason), and the short names of its reason (LEFT_KINDS), for describe's short forms."""
    numbers = list(dict.fromkeys(int(number) for number in re.findall(r"#(\d+)\b", re.sub(r"`[^`]*`", "", why))))
    # Its clauses, cut at each "; " outside code, each by its short names, or its kind if it holds no phrase; the clause
    # that names the page's pull requests aside.
    cuts = [match.start() for match in re.finditer("; ", re.sub(r"`[^`]*`", lambda code: "`" * len(code[0]), why))]
    clauses = [why[start:end] for start, end in zip([0] + [cut + 2 for cut in cuts], cuts + [len(why)])]
    kinds = [kind for clause in clauses if not re.fullmatch(r"#\d+(?:, #\d+)* names? it", clause)
             for kind in [label for phrase, label in LEFT_KINDS if phrase in clause] or [reason_kind(clause)]]
    return numbers, "; ".join(dict.fromkeys(kinds))


def left_line(page: str, why: str, names: list[str]) -> str:
    """The line of the short form of the planned pages left for an editor (describe) for *page*, left for *why*, with
    *names* given no page: the page, the pull requests that name it and the short names of its reason (left_reason),
    and how many declarations the batch withholds for it."""
    numbers, kind = left_reason(why)
    return f"- `{page}`, {numbered(numbers)}: {kind}" + (f"; {len(names)} given no page" if names else "")


class Description(str):
    """A batch's description (describe), with the form its list of the planned pages left for an editor took:
    "counted", the pages an earlier batch left the same way counted under it; "compact", every page by its article id,
    a line for each kind of reason; "" for any other, or no such list. make and verify name the form by it."""
    left_form: str = ""


# The sentences that open the two last forms of the planned pages left for an editor (describe): the pages an earlier
# batch left the same way counted under it, and every page by its article id, a line for each kind of reason.
COUNTED_FORM = ("Past the bound still, the pages that an earlier merged batch left the same way, each for the "
                "same reason, withholding the same declarations and named only by pull requests that batch covered, "
                "are counted under that batch instead of each having a line; pages newly left, pages this batch "
                "releases declarations for and pages whose reason changed keep theirs, and `verify` prints the full "
                "lists ([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)).")
COMPACT_FORM = ("Past the bound even so, each page is given by its article id and the pull requests that name it, "
                "on a line for each kind of reason, which counts its pages; `verify` prints the full lists, with the "
                "declarations withheld for each page ([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)).")


def describe(commit: str, base: str, head: str, plan: PlacementPlan, report: dict,
             sections: dict[str, list[str]], links: LinkPlan | None = None, full: bool = False,
             folders: list[Folder] = (), levels: list[Level] = (), rebase: list[str] = ()) -> Description:
    """A description for the batch's pull request, in Markdown. Every value in it is the repository's, a description's
    line that parse_place checked, an article id of a `Graph:` line, which ARTICLE matched, or a release that
    release_plan applied: a planned page's article id, a pull request's number and declarations the batch withheld.
    *rebase* holds the article ids of the released pages whose split pull request's refresh after the batch merges
    conflicts with the batch in the page's row (split_conflicts). While the description would hold BODY_LIMIT UTF-8
    bytes or more, 58,000 bytes, below GitHub's 65,536 characters, the list whose next shorter form saves the most gives
    way to it, one step at a time: how many entries the list holds, and a pointer to `verify`, which prints the
    description with every list in full (*full*). A form that keeps every entry goes before any that does not: the
    folders past Autoform's size limit give way to a short line a folder first. The planned pages released for a split
    and those left for an editor, the only record of the declarations a batch releases and withholds, give way last,
    once no other list can, and only to a line a page (left_line), and the pages left for an editor then, if
    LinkPlan.earlier holds any, to a line for each earlier batch that left some the same way, which counts them; their
    own lines stay for the others (see earlier_left); and, if LinkPlan.compact, to every page by its article id and the
    pull requests that name it, on a line for each kind of reason, which it gives way to only once no other list can
    give way at all. Once it fits, the lists that gave way take back their longer forms, the last to give way first, as
    far as the bound allows. The text is a Description, whose left_form names the form the list of the planned pages
    left for an editor took."""
    links = links or LinkPlan()
    left_part = None
    missing = report.get("missing", [])
    modules: dict[str, int] = {}
    for key in missing:
        modules[report["new"][key]] = modules.get(report["new"][key], 0) + 1
    folder_pages = sum(1 for path in changed_between(head, commit)
                       if path.startswith(roadmap_path()) and path.endswith("/README.md"))
    to_check = report.get("changed", [])
    pointer = f"`python3 scripts/graph/graph_batch.py verify {commit}`, run from a checkout of `main`, prints them all."
    lines = ["Graph: batch", "",
             f"Pages for the documented declarations that the Lean merged into `main` after `{base}`, up to `{head}`, "
             "left without one, made by `scripts/graph/graph_batch.py make` "
             "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)).", "",
             f"- {len(missing)} new pages, for declarations of {len(modules)} modules; {folder_pages} folder pages "
             "written or extended.",
             f"- {len(plan.added)} modules placed in `{fragments.GRAPH}/taxonomy/`, {len(plan.dropped)} placements of "
             "modules that no longer exist dropped."]
    if links.links or links.left:
        lines.append(f"- {len(links.links)} planned pages that merged pull requests' `Graph:` lines name linked to a "
                     f"declaration; {len(links.left)} left for an editor, and {len(links.withheld)} declarations that "
                     "may state them given no page"
                     + (f"; {released_count(links)} more, which may state "
                        f"{len(links.released)} of them, released for the pull requests that split those pages, and "
                        "given pages" if links.released else "") + ".")
    if links.held:
        lines.append(f"- {len(links.held)} planned pages on a hold list left unlinked, among those left for an editor, "
                     f"as the batch commit's `{HELD_TRAILER}:` trailers record.")
    if links.requested:
        lines.append(f"- {len(links.requested)} declarations withheld by request, given no page, as the batch "
                     f"commit's `{WITHHELD_TRAILER}:` trailers record.")
    if folders:
        lines.append(f"- {len(folders)} folders left past `autoform audit`'s size limit, for an editor to regroup.")
    if levels:
        lines.append(f"- {len(levels)} levels of the project map left wider than it shows at one level, for an editor "
                     "to nest.")
    lines.append("")
    # Each list: its forms, its lines in full and then those that stand for it in a description too long for GitHub,
    # each shorter than the one before, with whether it keeps every entry; and whether it gives way only once no other
    # list can.
    parts: list[tuple[list[tuple[list[str], bool, bool, str]], bool]] = []

    def part(title: str, intro: list[str], body: list[str], *short: str | list[str], keep: int = 0,
             last: bool = False, final: bool = False, names: tuple[str, ...] = ()) -> None:
        """A list, which gives way to each of *short* in turn, those shorter than the form before them: a line, which
        the pointer to `verify` follows, or lines of their own, the first *keep* of which keep every entry; once no
        other list can, if *last*; and to the last of *short*, if *final*, only once no other list can give way at
        all. *names* names the forms of *short*, for Description.left_form."""
        heading = [f"### {title}", ""]
        forms = [(heading + intro + body + [""], True, False, "")]
        for at, lines_of in enumerate(short):
            form = heading + (lines_of if isinstance(lines_of, list) else [f"{lines_of} {pointer}"]) + [""]
            if size("\n".join(form)) < size("\n".join(forms[-1][0])):
                forms.append((form, at < keep, final and at == len(short) - 1, names[at] if at < len(names) else ""))
        parts.append((forms, last))

    if plan.added:
        part("Placements", [], ["| Module | Field | Topic | From |", "| --- | --- | --- | --- |"]
             + [f"| `{item.module}` | `{item.to}` | `{item.title}` | {item.source} |" for item in plan.added],
             f"{len(plan.added)} modules placed, too many to list here:")
    if plan.dropped:
        part("Placements dropped", [], [f"- `{key}`" for key in plan.dropped],
             f"{len(plan.dropped)} placements dropped, too many to list here:")
    if links.requested:
        part("Declarations withheld by request", [],
             [f"{len(links.requested)} declarations are withheld by request and get no page: "
              + ", ".join(f"`{name}`" for name in links.requested) + "."],
             f"{len(links.requested)} declarations are withheld by request and get no page, too many to name here:")
    if links.links:
        part("Planned pages linked", [
            "A merged pull request's `Graph:` line names each of these planned pages, and the pull request adds one "
            "documented declaration in the page's topic that could state it, which the batch links. The page keeps its "
            "article id and its text, whose own `## Depends on` and `## Proof depends on` link nothing; its recorded "
            "kind and counterparts go, and so do those sections, which `sync_wiki.py lean-facts` writes for a linked "
            "page from the Lean. Compare each page with its declaration:", ""],
            [f"- linked `{link.article}` (kind `{link.kind}`) to `{link.declaration}` (a Lean `{link.keyword}`), from "
             f"#{link.number}'s `Graph:` line: `{link.page}`" for link in links.links],
            f"{len(links.links)} planned pages linked, too many to list here; compare each with its declaration:")
    if links.released:
        released = ("The batch maker released these declarations (`--release`): the batch would withhold them, as they "
                    "may state a planned page left for an editor, and gives them pages all the same. The page stays "
                    "planned and still states them until the pull request named narrows it and links it to a "
                    "declaration still withheld. That pull request targets `main` and is open and approved before this "
                    "batch merges. After this batch merges, every split pull request is refreshed, with `main` merged "
                    "in, and re-approved at its new head before it is queued; the refresh of each one flagged here "
                    "conflicts in the page's row, which is resolved by hand. The page and the new pages state the same "
                    "results only between this batch's merge and the split's. The batch commit's "
                    f"`{RELEASE_TRAILER}:` trailers record the releases, which `verify` reproduces")

        def created(item: Released) -> str:
            return "created after the batch base; left for an editor at head; " if item.created else ""

        def rebased(item: Released, short: bool = False) -> str:
            if item.article not in rebase:
                return ""
            return ("; its refresh conflicts" if short else f"; #{item.number}'s refresh after this batch merges "
                    f"conflicts with the batch in the page's row, which #{item.number} changes")

        part("Planned pages released for a split", [released + ":", ""],
             [f"- `{item.article}` (`{item.page}`), " + created(item) + f"narrowed and linked to `{item.stating}` by "
              f"#{item.number}: released " + ", ".join(f"`{name}`" for name in item.names) + "; still withheld: "
              + ", ".join(f"`{name}`" for name in item.kept) + rebased(item) for item in links.released],
             [released + f". A line a page gives how many it releases and keeps, too many to name here: {pointer}", ""]
             + [f"- `{item.article}` (`{item.page}`, #{item.number}, linked to `{item.stating}`): {created(item)}"
                f"{len(item.names)} released, "
                f"{len(item.kept)} still withheld{rebased(item, True)}" for item in links.released], last=True)
    if links.left:
        def intro(shown: str, end: str) -> list[str]:
            return [f"A merged pull request's `Graph:` line names each of these planned pages, and the batch cannot "
                    f"tell which declaration states it: it links none, and gives no page to the declarations {shown}, "
                    "which may state it. An editor links the page to the one that does, in a graph pull request; a batch "
                    "made after it with `--base` set to this one's base gives the others their pages. Until then, a "
                    "later batch may link the page to a later pull request's declaration, and those "
                    f"{shown} here then get their pages only from such a batch "
                    "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches))"
                    + (". A page on a hold list (`--held`), which its reason says, is left the same way whatever "
                       f"its candidates, and the batch commit's `{HELD_TRAILER}:` trailers record it"
                       if links.held else "") + end, ""]

        counted = ("A line a page gives the pull requests that name it, the short names of its reason and how many "
                   f"declarations the batch withholds for it, too many to name here: {pointer}")
        forms = [intro("counted", f". {counted}") + [left_line(page, why, names) for _, page, why, names in links.left]]
        named = [""]
        if links.earlier:
            by_batch = Counter(number for number, _ in links.earlier.values())
            named.append("counted")
            forms.append(intro("counted", f". {counted} {COUNTED_FORM}")
                         + [left_line(page, why, names) for article, page, why, names in links.left
                            if article not in links.earlier]
                         + [f"- {count} page{'s' * (count != 1)} that batch #{number} also left; "
                            f"`python3 scripts/graph/graph_batch.py verify {commit}` prints them"
                            for number, count in sorted(by_batch.items())])
        if links.compact:
            # Past the bound even so: every page by its article id and the pull requests that name it, a line a kind.
            kinds: dict[str, list[str]] = {}
            for article, _, why, _ in links.left:
                numbers, kind = left_reason(why)
                kinds.setdefault(kind, []).append(f"`{article}` ({numbered(numbers)})")
            named.append("compact")
            forms.append(intro("withheld for it", f". {COMPACT_FORM}")
                         + [f"- {kind} ({len(pages)}): {', '.join(pages)}" for kind, pages in kinds.items()])
        # Given way last, to a line a page, and then, past the bound still, to a line an earlier batch for the pages it
        # left the same way (earlier_left): the list is the record of what the batch withholds, and verify prints it.
        left_part = len(parts)
        part("Planned pages left for an editor", intro("listed", ":"),
             [f"- `{article}` (`{page}`): {why}" + ("; given no page: " + ", ".join(f"`{name}`" for name in names)
                                                   if names else "") for article, page, why, names in links.left],
             *forms, last=True, final=links.compact, names=tuple(named))
    if plan.unplaced:
        part("New modules left unplaced", [
            "Nothing placed them: they had no `Place:` line and took no placed module's declarations, or the notes "
            "below say why not. Placing one is a graph pull request that moves its pages (`regroup_folder.py place`, "
            "from a reviewed plan); for one with no pages, in a "
            "folder with no subject, it also runs the whole-project sync, which writes them "
            "([Maintaining the graph](docs/graph/maintaining.md)):", ""],
            [f"- `{module}`: " + (f"in `{subject}/not-yet-classified/`" if subject else
                                  "**no pages**, as its folder has no subject") for module, subject in plan.unplaced],
            f"{len(plan.unplaced)} new modules left unplaced, {sum(1 for _, subject in plan.unplaced if not subject)} "
            "of them with no pages, as their folder has no subject, too many to list here:")
    if plan.subjectless:
        part("Changed modules with no pages", [
            "Their folders have no subject, so their new documented declarations get no pages until a graph pull "
            "request places them and runs the whole-project sync:", ""], [f"- `{module}`" for module in plan.subjectless],
            f"{len(plan.subjectless)} changed modules with no pages, too many to list here:")
    if plan.notes or links.notes:
        part("Left for an editor", [], [f"- {note}" for note in plan.notes + links.notes],
             f"{len(plan.notes) + len(links.notes)} notes for an editor, too many to list here:")
    for kind, title in sync.REPORT:
        if kind in EDITOR_ITEMS and sections.get(kind):
            part(title, [], ["```text"] + sections[kind] + ["```"],
                 f"{len(sections[kind])} lines, too many to list here:")
    if folders:
        part("Folders past Autoform's size limit", [
            "The batch takes these folders past the number of articles `autoform audit` allows directly in one "
            "(`overfull-container`), or adds to them while they are past it already, counted as Autoform counts them. "
            "A batch is exactly what `make` writes, so an editor regroups each in a graph pull request "
            "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)):", ""],
            [f"- {code_span(folder.page)}: {folder.count} articles, past its limit of {folder.limit} "
             f"({folder.before} before)" for folder in folders],
            [f"The batch takes these {len(folders)} folders past the number of articles `autoform audit` allows "
             "directly in one, or adds to them while they are past it already: an editor regroups each in a graph pull "
             "request ([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)). A line a folder gives how many "
             "articles it holds directly, its limit and how many it held before, too many to say in full here: "
             f"{pointer}", ""] + [f"- {code_span(folder.page)}: {folder.count}, limit {folder.limit}, "
                                  f"{folder.before} before" for folder in folders],
            f"{len(folders)} folders past Autoform's size limit, too many to list here:", keep=1)
    if levels:
        part("Map levels wider than the map shows", [
            "The batch leaves these levels of the project map with more parts directly below them than the map shows "
            "at one level, or adds parts to them while they are past it already, counted as `autoform audit` counts "
            "them (`map-overwide`). The map shows their parts in generated groups titled as pages of the level, so an "
            "editor nests some of them in new folders in a graph pull request "
            "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)):", ""],
            [f"- {code_span(level.page)}: {level.count} parts, past the map's {level.limit} ({level.before} before)"
             for level in levels],
            [f"The batch leaves these {len(levels)} levels of the project map wider than the map shows at one level, "
             "or adds parts to them while they are past it already: an editor nests some of their parts in new folders "
             "in a graph pull request ([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)). A line a "
             "level gives how many parts it holds and how many it held before, too many to say in full here: "
             f"{pointer}", ""] + [f"- {code_span(level.page)}: {level.count}, {level.before} before"
                                  for level in levels],
            f"{len(levels)} map levels wider than the map shows, too many to list here:", keep=1)
    if to_check:
        part("Pages to check", [f"Their declaration's docstring changed after `{base}`, up to `{head}`:", ""],
             ["```text"] + to_check + ["```"],
             f"{len(to_check)} pages whose declaration's docstring changed, too many to list here:")
    for title, key in (("Held back, so with no page", "held"), ("Listed as duplicates, so with no page", "duplicates")):
        if report.get(key):
            part(title, [], ["```text"] + report[key] + ["```"], f"{len(report[key])} declarations, too many to list here:")
    if links.unchanged or links.linked:
        named: dict[int, list[str]] = {}
        for article, numbers in links.linked.items():
            for number in numbers:
                named.setdefault(number, []).append(article)
        body = []
        if links.unchanged:
            body += ["```text"] + [f"{article} ({numbered(numbers)}): {why}".replace("`", "")
                                   for article, numbers, why in links.unchanged] + ["```"]
        if links.linked:
            body += ([""] if body else []) + [f"Pages linked already, {len(links.linked)}, by the pull request that "
                                              "names them:", "", "```text"]
            body += [f"#{number}: {' '.join(articles)}" for number, articles in sorted(named.items())] + ["```"]
        # The short form keeps how many ids each kind of reason leaves as they are (reason_kind).
        counted = Counter(reason_kind(why) for _, _, why in links.unchanged)
        part("Pages named on `Graph:` lines, left as they are", [], body,
             f"{len(links.linked)} ids name pages linked already"
             + "".join(f"; {count} ids: {why}" for why, count in sorted(counted.items())) + ", too many to list here:")
    part("New pages by module", [], [f"- `{module}`: {count}" for module, count in sorted(modules.items())],
         f"{len(missing)} new pages, for declarations of {len(modules)} modules, too many to list here:")
    tail = ["## Validation", "",
            f"- `python3 scripts/graph/graph_batch.py verify {commit}`, from a checkout of `main` that has `{head}`: the "
            "placements are main's with the placement plan applied, and the scoped check finds the wiki in step, "
            "exactly what the sync writes"
            + (f" once the {len(links.links)} planned pages of the link plan are linked" if links.links else "")
            + (f", withholding {len(links.withheld)} declarations" if links.withheld else "")
            + (f" and releasing {released_count(links)} for {len(links.released)} planned "
               f"pages an editor splits, as its `{RELEASE_TRAILER}:` trailers say" if links.released else "")
            + (f", leaving {len(links.held)} planned pages on a hold list unlinked, as its `{HELD_TRAILER}:` trailers "
               "say" if links.held else "")
            + (f", giving {len(links.requested)} declarations no page by request, as its `{WITHHELD_TRAILER}:` "
               "trailers say" if links.requested else "") + "."]
    # The form each list takes.
    chosen = [0] * len(parts)

    def joined() -> str:
        return "\n".join(lines + [line for (forms, _), at in zip(parts, chosen) for line in forms[at][0]] + tail)

    # The lists that gave way, a list once a step, in the order they did.
    taken: list[int] = []
    while not full and size(joined()) >= BODY_LIMIT:
        # The list whose next form saves the most, the earlier one on a tie: a form that keeps every entry before any
        # that does not, a last list's only once no other list can give way, and a final form only once nothing else
        # can.
        steps = [(not forms[chosen[index] + 1][2], forms[chosen[index] + 1][1], not last,
                  size("\n".join(forms[chosen[index]][0])) - size("\n".join(forms[chosen[index] + 1][0])), -index)
                 for index, (forms, last) in enumerate(parts) if chosen[index] + 1 < len(forms)]
        if not steps:
            break
        chosen[-max(steps)[4]] += 1
        taken.append(-max(steps)[4])
    # Once it fits, each step is undone in turn, the last first, where the description still fits: a list need not stay
    # short when a later one made room for it, and the last list keeps its short form only if its full one cannot fit
    # with every other list at its shortest.
    if size(joined()) < BODY_LIMIT:
        for index in reversed(taken):
            chosen[index] -= 1
            if size(joined()) >= BODY_LIMIT:
                chosen[index] += 1
    text = Description(joined() + "\n")
    if left_part is not None:
        text.left_form = parts[left_part][0][chosen[left_part]][3]
    return text


def too_long(text: str) -> bool:
    """Whether a description passes BODY_LIMIT, as describe measures it: in UTF-8 bytes, without the final line
    feed."""
    return size(text.removesuffix("\n")) >= BODY_LIMIT


def size(text: str) -> int:
    """How many bytes *text* takes in UTF-8, as BODY_LIMIT counts them."""
    return len(text.encode("utf-8"))


def body_problem(text: str) -> str | None:
    """What is wrong with a description that describe leaves past BODY_LIMIT, as it measures it (in UTF-8 bytes, without
    the final line feed), once every list has given way as far as it can, the planned pages released for a split and
    those left for an editor a line each, and those an earlier batch left the same way counted under it, and then
    given by their ids, a line a kind of reason: GitHub would not take it with room to spare. None for any other."""
    if not too_long(text):
        return None
    return (f"the batch's description would still have {size(text)} bytes, more than a batch's description may "
            f"hold ({BODY_LIMIT}), once every list has given way as far as it can, the planned pages released for a "
            "split and those left for an editor to a line each, and those an earlier batch left the same way counted "
            "under it, and then given by their ids, a line a kind of reason: split the range, choosing an earlier end "
            "commit: make the batch on a checkout of an earlier commit of main, and the rest in a batch after it")


def run_verify(options) -> int:
    commit = commit_of(options.commit)
    head = commit_of("HEAD")
    if head == commit:
        raise BatchError("run verify from an up-to-date checkout of main, not from the batch itself: its checks are "
                         "against main's history, and they run this checkout's copy of the scripts")
    found = batch_of(commit, head)
    if found is None and (refreshed := refresh_links(commit, head)):
        made_after(refreshed[0], refreshed[2])
        raise BatchError(f"{commit} is a refresh of the batch {refreshed[0]}, made after the cutover, on "
                         f"{refreshed[2]}, which takes none: each of its placements and rows is a file of its own, "
                         "which git merges alone", f"verify the batch itself, or {NEW_BATCH}")
    if found is None:
        raise BatchError(f"{commit} is not a batch of this checkout's main: one commit, with make's message and its "
                         f"{BASE_TRAILER} and {THROUGH_TRAILER} trailers, on the commit the second names, both commits "
                         "on main's first-parent history, that changes only a batch's files. Run verify from an "
                         "up-to-date checkout of main")
    made_after(commit, found[1])
    # From a newer main, the batch must still merge into it as it is.
    onto = head if head != found[1] and not is_ancestor(head, commit) else None
    use_merged(options.merged, *found, options.bodies)
    bodies = bodies_for(*found, options.bodies, checked=head)
    merged_bodies(options.bodies, bodies, *found)
    verdict = verify_commit(commit, bodies, onto=onto, recompute=True)
    refused, doubtful = math_issues(verdict.through, commit)
    if refused:
        raise BatchError(math_problem(refused))
    if doubtful:
        sys.stdout.flush()
        print(math_warning(doubtful), file=sys.stderr, flush=True)
    # What the reviewer reads: recomputed here, not taken from the pull request's description, which can be edited.
    report, sections = verdict.made
    folders = overfull_folders(verdict.through, commit)
    levels = overwide_levels(verdict.through, commit)
    rebase = split_conflicts(verdict.through, commit, verdict.links.released)
    whole = describe(commit, verdict.base, verdict.through, verdict.plan, report, sections, verdict.links, full=True,
                     folders=folders, levels=levels, rebase=rebase)
    text = describe(commit, verdict.base, verdict.through, verdict.plan, report, sections, verdict.links,
                    folders=folders, levels=levels, rebase=rebase)
    if too_long(text) and verdict.links.left:
        # As make does it: past the bound still, the pages an earlier batch left the same way are counted under it.
        try:
            verdict.links.earlier, notes = earlier_left(verdict.base, verdict.through, verdict.links, bodies,
                                                        options.bodies)
        except BatchError as error:
            # The commit checks all the same: only the description's counted form needs those descriptions, which
            # --body asks for.
            if options.body:
                raise
            verdict.links.earlier, notes = {}, [f"no page is counted under an earlier batch: {error}"]
        sys.stdout.flush()
        for note in notes:
            print(f"note: {note}", file=sys.stderr, flush=True)
        text = describe(commit, verdict.base, verdict.through, verdict.plan, report, sections, verdict.links,
                        folders=folders, levels=levels, rebase=rebase)
        if too_long(text):
            # As make does it: past the bound even so, every page left for an editor by its id, a line a kind.
            verdict.links.compact = True
            text = describe(commit, verdict.base, verdict.through, verdict.plan, report, sections, verdict.links,
                            folders=folders, levels=levels, rebase=rebase)
    print("\nWhat the batch does, as verify recomputes it from main, every list in full (read this, not the pull "
          "request's description):\n")
    print(whole)
    if verdict.links.withheld:
        print(f"The declarations it withholds, so with no page: {', '.join(verdict.links.withheld)}")
    if verdict.links.held:
        print(f"The planned pages on its hold list, so left unlinked: {', '.join(verdict.links.held)}")
    if verdict.links.requested:
        print(f"The declarations withheld by request, so with no page: {', '.join(verdict.links.requested)}")
    if verdict.links.released:
        print("The declarations it releases for the planned pages an editor splits, so with pages: "
              + "; ".join(f"{item.article} (#{item.number}, linked to {item.stating}): {', '.join(item.names)}"
                          + (", a split whose refresh after the batch merges conflicts" * (item.article in rebase))
                          for item in verdict.links.released))
    counted: dict[int, list[str]] = {}
    for article, (number, _) in verdict.links.earlier.items() if text.left_form == "counted" else ():
        counted.setdefault(number, []).append(article)
    for number, articles in sorted(counted.items()):
        print(f"The description counts these planned pages under the batch merged in #{number}, which left them the "
              f"same way: {', '.join(sorted(articles))}")
    if text != whole:
        print(f"\nThe description gives some of these lists in short form, to stay within GitHub's limit: "
              f"{size(text)} bytes, against {size(whole)} in full"
              + (f"; it gives the {len(verdict.links.left)} planned pages left for an editor by their article ids, "
                 "on a line for each kind of reason" if text.left_form == "compact" else
                 f"; it counts {len(verdict.links.earlier)} planned pages that earlier batches left for an editor the "
                 "same way under those batches" if text.left_form == "counted" else "") + ".")
    # As make: a description no form fits is written nowhere, the report above printed all the same. The commit checks
    # all the same: without --body, which asks for that description, verify says so and succeeds.
    if problem := body_problem(text):
        if options.body:
            raise BatchError(f"{problem}; --body writes nothing")
        print(f"note: {problem}; the commit checks all the same, as above")
    if options.body:
        options.body.write_text(text, encoding="utf-8")
    return 0


def refresh_message(commit: str, through: str, onto: str, placements: PlacementMerge) -> str:
    """The message refresh wrote, before the cutover, for its refresh of the batch *commit*, made on *through*, with
    the commit of main *onto*, which check_refresh takes as the whole message of such a refresh. It carries none of
    the batch's trailers (`Graph-sync-release:`, `Graph-sync-held:`): they are read from the batch commit itself, where
    the refresh's first-parent line starts (refresh_links), which no refresh changes."""
    summary = (f"Merges main at {onto[:12]} into the graph-sync batch {commit[:12]}, made on {through[:12]}, with "
               f"{TAXONOMY_PATH} merged placement by placement: {len(placements.main)} placements taken from main. "
               "Made by scripts/graph/graph_batch.py refresh.")
    return "\n".join([refresh_subject(commit, onto), "", textwrap.fill(summary, 72), ""])


def run_refresh(options) -> int:
    """refresh merged main into the pull request of a batch made before the cutover whose taxonomy git could not merge,
    as refreshed_tree writes it, which base, make and verify re-check (check_refresh): since the cutover, it says why it
    writes nothing. A batch made after it needs no refresh, each of its placements and rows a file of its own, which git
    merges alone, so that a file git cannot merge is one entity both sides change, a real conflict; and one made before
    it no longer merges into main, which no longer has the files it changes."""
    head = commit_of("HEAD")
    commit = commit_of(options.commit)
    if found := batch_of(commit, head):
        batch, through = commit, found[1]
    elif refreshed := refresh_links(commit, head):
        batch, through = refreshed[0], refreshed[2]
    else:
        raise BatchError(f"{commit} is neither a batch of this checkout's main nor a refresh of one: give the batch "
                         "pull request's head, and run refresh from an up-to-date checkout of main")
    if legacy(through):
        raise BatchError(f"the batch {batch} was made before the cutover to a file an entity "
                         f"(scripts/graph/fragments.py), on {through}: it changes the files of the legacy layout, "
                         "which main no longer has once it is cut over, and refresh writes no refresh since the "
                         "cutover", NEW_BATCH)
    raise BatchError(f"the batch {batch} was made after the cutover, on {through}: each of its placements and rows is "
                     "a file of its own, which git merges alone, so that it needs no refresh; a file git cannot merge "
                     "into main is one entity both sides change, a real conflict, for which the batch is made again "
                     "from a fresh main")


def run_base(options) -> int:
    head = commit_of(options.rev)
    if found := last_batch(head):
        commit, base, through = found
        print(f"Last batch: {commit}, from {base} up to {through}.")
    if start := next_start(head, found):
        if not found or start[0] != found[2]:
            print(f"{RESOLVED_PATH} records {start[0]} as synced, newer than any batch's end.")
        print(f"The next batch starts from {start[0]}.")
        return 0
    print("No batch on this branch yet: the first batch takes its base from --base.")
    return 1


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(prog="graph_batch.py", description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    making = commands.add_parser("make", help="commit the next batch on a clean checkout of main")
    making.add_argument("--base", metavar="REV", help="where the batch starts: the first batch's base, or an earlier "
                                                      "commit than where the last batch ended")
    making.add_argument("--bodies", type=Path, metavar="FILE",
                        help="the pull requests' descriptions, as JSON: those the batch's range merged and, for a "
                             "description too long to list every planned page it leaves for an editor, those of each "
                             "merged batch whose range reaches past its base")
    making.add_argument("--merged", type=Path, metavar="FILE",
                        help="a merged-PR list, as JSON: every pull request merged in the batch's range, for a main "
                             "that merges some other than with the merge queue's merges (read_merged)")
    making.add_argument("--body", type=Path, metavar="FILE",
                        help="write a description for the pull request, outside the checkout")
    making.add_argument("--release", action="append", default=[], type=release_argument,
                        metavar="AF@PR:STATING=DECL[,DECL...]",
                        help="give pages to declarations the batch withholds for the planned page AF, which the open "
                             "pull request PR narrows and links to STATING, which stays withheld; one per page")
    making.add_argument("--held", type=Path, metavar="FILE",
                        help="a hold list: article ids, one a line, with blank lines and # comments; a planned page "
                             "on it that a Graph: line names is left for an editor, never linked")
    making.add_argument("--withhold", type=Path, metavar="FILE",
                        help="declarations to give no page by request: Lean names, one a line, with blank lines and "
                             "# comments, each one the batch would give a new page")
    verifying = commands.add_parser("verify", help="check that a commit is exactly the batch make writes")
    verifying.add_argument("commit", metavar="REV", help="the batch's head commit")
    verifying.add_argument("--bodies", type=Path, metavar="FILE",
                           help="the pull requests' descriptions, as JSON, as make takes them")
    verifying.add_argument("--merged", type=Path, metavar="FILE",
                           help="the merged-PR list, as JSON, as make takes it")
    verifying.add_argument("--body", type=Path, metavar="FILE",
                           help="also write the description verify recomputes, outside the checkout")
    refreshing = commands.add_parser("refresh", help="say why a batch's pull request no longer takes a refresh")
    refreshing.add_argument("commit", metavar="REV", help="the batch pull request's head: the batch, or a refresh of it")
    basing = commands.add_parser("base", help="print the last batch and where the next one starts")
    basing.add_argument("rev", nargs="?", default="HEAD", metavar="REV")
    options = parser.parse_args(argv)
    pin_git()
    try:
        # The runner first: a git too old, or none, stops every command before it does anything.
        runner_preflight()
        try:
            # The checkout the batch reads and writes: one folder, its roadmap not empty, the folder of its commit HEAD
            # too.
            graph_folder.consistent(wiki.ROOT, run=git)
        except graph_folder.FolderError as error:
            print(f"error: {error}", file=sys.stderr)
            return graph_folder.REFUSED
        return {"make": make, "verify": run_verify, "refresh": run_refresh, "base": run_base}[options.command](options)
    except (BatchError, sync.GitError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    except subprocess.CalledProcessError as error:
        stderr = error.stderr.decode("utf-8", "replace") if isinstance(error.stderr, bytes) else error.stderr or ""
        print(f"error: {' '.join(map(str, error.cmd))} failed: {stderr.strip()}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
