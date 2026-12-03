# Pipeline health

`scripts/pipeline_health.py` answers "where is the pull-request pipeline slow, and
why", which the merge rate alone cannot: it is one number at the end of a queue, so
a fall in it says that something is wrong without saying what. The script measures
each stage of a pull request's life separately (arrival rate, departure rate,
current depth, how long its occupants have waited, and median dwell), each against
a trailing baseline, and names the cause of a fall in merges: a stage backing up,
an intake that has thinned, both, or neither. The method is Tau Ceti's
([its health page](https://taucetiproject.org/health.html) and `pipeline_health.py`
in [TauCetiTools](https://github.com/TauCetiProject/TauCetiTools); see `NOTICE`).

Run main's copy, with `python3 -I`, rather than one on a pull request's branch: it
runs with your GitHub token. `--html` loads `scripts/pipeline_health_html.py` by its
file name, without adding `scripts/` to the import path.

```sh
python3 -I scripts/pipeline_health.py                      # read GitHub, print the report
python3 -I scripts/pipeline_health.py --json               # the result as JSON
python3 -I scripts/pipeline_health.py --html health.html   # also a standalone page
python3 -I scripts/pipeline_health.py --dump-data snap.json
python3 -I scripts/pipeline_health.py --data snap.json     # replay: no network
python3 -I scripts/pipeline_health.py --data snap.json --as-of 2026-12-01T12:00:00Z
```

A live run reads GitHub with `GH_TOKEN` or `GITHUB_TOKEN`, else `gh auth token`,
and the site's `tasks.json` and `graph-tasks.json`. It reads the pull requests
touched in the last 30 days (`--history-days`) with their timelines, the open pull
requests' live state, the runs of the `CI` workflow over the window, the baseline
and the seven days of replays, and the job timings of a sample of runs (`--jobs-per-day`, 0 to skip). That is
about 500 points of the hourly GraphQL budget and 1,800 REST requests, and takes
twenty to thirty minutes, plus a request for each failed run whose update time may
have been moved (below). It only reads. The snapshot is as of the end of the live read,
and the history is read up to that instant; open pull requests that GitHub's search
has not indexed yet are read by number. A search or a run listing returns at most
1,000 results, so the read splits busy periods down to a minute; a minute still over
that (read as far as a search goes), a search window that comes up short over two
reads, or a listing whose pages end before its count is recorded in the snapshot as a
data gap, once, with its whole count, and no diagnosis is made
for a period that overlaps one (the stage table is still shown). A gap among pull
requests spans from when they were created (or the start of the history) to the end
of the read, as they may have been active at any time since; one among CI runs spans
their creation and the seven hours they may have run (a missed run can also hide a
push, leaving its pull request's rebuilt head behind until its next push). Once the
open pull requests missing from the search have been read by number, each open pull
request still unread is recorded as its own gap, from its creation (or the start of
the history, if later). Which search counted it cannot be told, so it fills no window:
a window it was missing from stays short too, and the report says the two may be the
same pull requests rather than adding them up. The search for long-untouched
open pull requests only loses members after its count, and can count only pull
requests in the list of open ones read just before it, unless GitHub's search index
lags behind a close in the minutes before the read: one of its windows keeps a gap only
when it counts more than it returned and that list can fill (the pull requests of the
list created in it before the history began and not updated between then and the
read, as one updated in that time was counted by the other search).
A window of the search for recently updated pull requests holds what it returned and
the pull requests read by number that were created in it and updated since the history
began, and its gap closes once that is as many as the search counted then and counts
again now. A read of that search that reaches its window's count is checked against a
count taken right after it, as a pull request touched for the first time between the
count and the read can be returned without having been counted. A CI listing whose
pages repeat a run counts and keeps it once. Pull requests change while they are read
and the index lags, so this accounting is close, not exact: a touch at the wrong moment
can leave a window short (a gap where nothing is missing, which withholds a diagnosis:
say a long-untouched pull request touched a minute before the read, which a lagging
index still counts as untouched), or, more rarely, hide a missing pull request (one
touched during the read standing in for one the search for untouched ones counted
and lost). The rules lean to the first, which shows. The report gives unread open
pull requests, pull-request searches and CI listings that came up short separately. Snapshots written before the gaps, the run
completions and the check runs' ids and apps were recorded (schema v2) still replay,
without them. A replay is measured as at the snapshot's
time unless `--as-of` says otherwise (a time without an offset is UTC; `--as-of` goes
with `--data` only). A snapshot covers from the later of the start of its
pull-request history and an hour into its CI history: a measure whose window and
baseline reach further back, or an `--as-of` after the snapshot, is refused, and the
daily replays it cannot cover are left out. A measure of an earlier instant reads
nothing from after it (a run still going then has no outcome yet), and leaves out what
only the live state can say: current depths fall back to the rebuilt stages, and the
runway, "approved, not queued", the draft claims and the age of open pull requests
are omitted. The live state is used only for a measure at the snapshot's own time
(and only when the live read ended within ten minutes of it). Job timings are sampled
from the runs of the window and baseline before the snapshot, so a measure of an
earlier instant has fewer of them.

## Stages

ATLAS has no lifecycle labels, so each pull request's stage at an instant is
rebuilt from its GitHub timeline and from the `CI` runs on its head commits, in
this order:

| Stage | When | Owned by |
| --- | --- | --- |
| (none) | closed or merged | |
| `draft` | a draft: a claim or work in progress | author |
| `in-merge-queue` | between `added to merge queue` and its removal | project |
| `awaiting-CI` | no result on the head that counts yet: a run going (unless an older run on the head passed), a run waiting for approval, a re-run after a failure, or every run cancelled (unless a change request stands on the head: Codex cancels the run of a head it asks changes on, so the author owes the next move) | project |
| `ci-failed` | the head's latest finished run that was not cancelled failed, and no newer run is going | author |
| `changes-requested` | a reviewer's latest standing review requests changes on the exact head | author |
| `approved` | a reviewer's latest standing review approves the exact head, and none requests changes | project |
| `awaiting-review` | otherwise: CI green, and no decision at the head, or a change request on an earlier head that still stands (but see Codex below) | project |

Head commits and the times they were pushed come from the CI runs this pull request
pushed (a run's creation is its push's time) and from force-push events; a push back
to an earlier commit makes it the head again. A run shows this pull request pushing
its head when it lists the pull request (GitHub lists a run's pull requests only while
they are open), or ran on the pull request's branch while it was open, by its close,
merge and reopen events, whatever other pull request holds the commit (a deleted
fork's pull request has no owner, so there the run's commit must be the pull request's
too, and a run that two such pull requests could claim moves neither head); a run that only shares a commit, on another branch, says that commit was tested
and counts for its result, but moves no head, except that a commit shared by stacked
pull requests goes only to the one that ran it. A new head starts
a new `awaiting-CI` spell, as a re-applied label would; CI running again on a head
that has passed, as it does when a draft is marked ready, does not. A dismissed
review stops counting when it is dismissed, matched to its dismissal by the review's
id. An approval counts only on the exact head (CONTRIBUTING.md, How PRs merge),
while a reviewer's change request stands until that reviewer reviews again or it is
dismissed, on any head: on the head it puts the pull request with its author, and on
an earlier head it holds the pull request in `awaiting-review` until that reviewer
looks again. `scripts/queue/preflight.py` checks this for every reviewer but Codex.
A review whose author GitHub no longer names (a deleted account) is read as it is,
but never as a person's approval.

Codex's change requests (reviews by the workflow login) follow CONTRIBUTING.md's
Codex rules as far as the timeline can show them. One on an earlier head clears
when the approval at the exact head says how each of its findings was addressed;
the timeline cannot show what an approval says, so a named person's approval of the
exact head after it counts as `approved`, and "approved, not queued" lists such a pull
request under its own reason, for whoever queues to check. One dismissed while its
commit was the head still blocks that head, until a person approves a later one,
whatever Codex reviews afterwards; one dismissed on an earlier head no longer blocks. Every review by the workflow login is
taken to be Codex's. GitHub takes a merging pull request out
of the queue a second before it merges it; the pull request stays `in-merge-queue`
until the merge.

The current depth of each stage is the open pull requests' live state: draft or
not, their merge-queue entry, and the required checks on their head as main's rules
list them, each read by the rules above (newest first by check-run id, as preflight
orders them; cancelled runs skipped, a run going after an older pass reopening nothing), with the review state of that head worked out from
the timeline as above. Where main's rules name the app that must report a check, a
run counts only if it says it came from that app, as preflight requires. A pull
request with more than a hundred check runs on its head may have its required checks
on a later page: its draft flag and queue entry are still read live, but a stage that
rests on the checks is the rebuilt one (a rebuilt draft or queue entry that the live
flags deny becomes `awaiting-CI`, CI unknown), counted as inferred and left out of
the agreement figure.
GitHub's own review decision is not used: main has no rule that dismisses an
approval when a new head is pushed, so it still reads approved after one. Rates and
dwell come from the rebuilt history. The report says how often the live and rebuilt
stages agree; they differ mostly for pull requests that moved between the two reads.

Approximations: only the `CI` workflow is followed (`source-diagnostics` and
`guard` are fast); a re-run of a failed build reads as pending from the original
run's creation; a push to a conflicting pull request triggers no CI and so is not
seen, which is why the live table counts conflicting pull requests per stage
instead of making a conflict a stage; heads pushed before the CI history read are
taken to have passed. A run finishes at its update time, except a failed run whose
update GitHub may have moved to when its pull request closed: one updated within two
minutes of any close or merge of a pull request on its branch (for a deleted fork, one
whose commits include the run's), at least twenty minutes
after it started (a failure quicker than that is no doubt over), or more than seven
hours after it started (CI's longest path is the six-hour build). A live read takes
such a run's finish from its jobs, when the listing returned every job and each had
finished. Without that (an older snapshot, or jobs that could
not be read), its finish is an estimate: its update time, or seven hours after it
started if that is sooner. The CI section counts these estimates and leaves them out
of run time; the stages use them as they are. The head a pull request opened with is that of its first CI
run when that run is created within five minutes of opening (runs from before the
opening, which a commit shared with another branch brings in, are not its pushes), else its last commit in
timeline order dated by then; when a rewritten history shows none, it is unknown,
and counts as passed only before the CI history. GitHub works out mergeability lazily: the live read asks
again after a pause, and pull requests still unknown are counted as such, so the
conflict counts are a lower bound.

## Reading it

**Depth is not evidence.** A deep stage that drains as fast as it fills is healthy.
The bottleneck is chosen on arrivals outrunning departures, and on a spell in the
stage taking longer than it used to.

**Waiting and dwell are different questions.** The waiting figures describe the
pull requests in a stage now; the dwell describes how long a spell in it takes. A
census catches long spells more often than short ones, so the occupants of a healthy
stage are older than its typical spell. Waiting ages are read only where the live
stage agrees with the rebuilt one, and the author's two stages share one clock.

**Dwell counts the spells that have not ended.** The median dwell is a
Kaplan–Meier estimate over the spells that began in the period, censoring those
still running at its end: the first duration at which the estimated share still in
the stage is a half or less, and empty when the estimate never falls that far before
follow-up runs out.

**Filling is asked as added drain time.** A project-owned stage is filling when
the window's net arrivals, counted in whole pull requests, are at least one and add
more than half an hour of work at the pace the stage normally clears; without a
baseline pace it falls back to a rate margin.

**A stall is asked as survival.** A stage has stalled when over half of the spells
that began in it are still running at twice its normal median dwell, judged only
on cohorts of at least 20 spells. A spell that ends exactly then has left; when
follow-up ends before that horizon with spells still running, nothing says how long
they will last, so no stall is reported. (Tau Ceti's version counts the former as
still running and extrapolates the latter.)

**Cause.** Merges below 75% of the baseline are explained by the worst filling or
stalled project-owned stage, by fewer pull requests arriving, by both, or reported
as unexplained. Author-owned stages and drafts are reported and never blamed. A
stage that is building is reported even while merges hold. The same test is
replayed at the same hour on each of the last seven days to show whether the
diagnosis is stable.

## Beyond the stages

Seven-day figures (where merged pull requests spent their time, who opens, approves
and queues, time to merge over the week, the runway's pace) need seven days of
history before the instant measured; with less they are left out rather than shown
short.

- **Where merged pull requests spent their time:** the hours that the pull
  requests merged in the last seven days spent in each stage, summed.
- **Approved, not queued:** open pull requests that are neither drafts nor queued, by
  their live flags whatever their stage, whose required checks' newest runs all
  passed, as preflight reads them, and that have a standing approval of their exact
  head, by the first thing GitHub shows that stands between them and the queue under
  CONTRIBUTING.md and `scripts/queue/preflight.py`: a base other than `main` (a stack
  is queued from its top), a conflict, a change request still standing, an
  earlier-head Codex change request that only the approval's text can clear,
  approvals only from a workflow login, or only from an account GitHub no longer names
  (CONTRIBUTING.md asks for an approval attributable to a person), a CI run created more than six hours ago
  (preflight's limit), or mergeability GitHub has not worked out yet. Pull requests
  whose required checks the rollup did not hold in full are counted apart, unjudged.
  The checks are read approximately as preflight reads them: a required check's
  newest run must have finished as a success, or as a skipped `build` (preflight
  accepts only CI's own scoped skip, which the rollup does not show).
  What is left is "no blocker found among the checks shown", not "ready to merge":
  preflight also ties each check run to the pull request, checks that the CI run used
  `main`'s current pins and workflows and that no pull request queued ahead changes
  the pins, that the merge queue holds nothing that conflicts, that no declaration is
  duplicated, and Codex's verdict (and warns of a heavy rebuild), and asks for a maintainer's review of a change to the required checks'
  code, the workflows or preflight itself; CONTRIBUTING.md asks that an approver be a
  person who did not commit to the pull request. None of that is checked here.
  Preflight's missing Codex verdict, which every pull request has while Codex gives
  none, is left out.
- **Draft claims:** open drafts, how long since their last push, and the ready
  tasks they name by article id, which `next_task.py` skips; it also matches Lean
  declaration names, so this is a lower bound.
- **Who opens, approves and queues:** pull requests opened per author with what
  had become of them by the instant measured (a close that a later reopen undid
  still counts as a close before it), approvals per reviewer and merge-queue admissions per account,
  over seven days, and the longest stretches with no approval at all over fourteen
  days, the one still running and the one from the start of the fourteen days
  included.
- **Merge queue:** why pull requests left the queue, with how long they were
  queued, and the failed merge-group runs, most of which fail only because a pull
  request ahead of them broke the build: for each, the first exit of its pull request
  after the group was built (a removal for failed checks or a merge is what it says;
  any other exit before the run finished, by hand say, may have come before or after
  the group's first failed check, which the run's times do not show, so it is counted
  apart, as left before the run finished; when that finish is only an estimate, an
  exit before the run's last update is of unknown order, as only that update bounds
  it), and
  separately whether that pull request merged after the group was built, by the
  instant measured, so that one removed and queued again before merging counts as
  merged.
- **Review rounds:** for pull requests merged over the window and baseline, change
  requests received plus one, and how many never entered `awaiting-review`.
- **Opened, merged and closed per day:** a close without a merge counts on its day
  unless a reopen had undone it by the instant measured (the closed event that comes
  with a merge is no such close); only whole days of the history appear.
- **Runway:** the ready tasks of `tasks.json` against the tasks that merged pull
  requests named on their `Tasks:` lines per day over the last seven complete days
  (the chart shows the fortnight before, as far as the history covers it),
  leaving out graph-sync batches and pull requests naming more than 25 tasks. A
  rough model, not a forecast.
- **CI:** runs per day by event, the share that failed, run time, and from the
  sampled jobs the `build` job's time and how long jobs waited for a runner, over the
  window and baseline. Daily charts show the whole calendar days of the CI history
  in that period, a day without runs included (its failure share unknown), so
  neither a partial first day nor today appears. A failed run whose finish is an
  estimate (above) is counted, but left out of run time.

The tests (`scripts/test_pipeline_health.py`) build snapshots by hand and need no
network.
