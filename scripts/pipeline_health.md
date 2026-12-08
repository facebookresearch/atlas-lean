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
runs with your GitHub token.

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
twenty to thirty minutes. It only reads. The snapshot is as of the end of the live read,
and the history is read up to that instant; open pull requests that GitHub's search
has not indexed yet are read by number. A replay is measured as at the snapshot's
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
| `awaiting-review` | otherwise: CI green, and no decision at the head, or a change request on an earlier head that still stands | project |

Head commits and the times they were pushed come from the CI runs they triggered
(a run's creation is its push's time) and from force-push events; a push back to an
earlier commit makes it the head again. A new head starts
a new `awaiting-CI` spell, as a re-applied label would; CI running again on a head
that has passed, as it does when a draft is marked ready, does not. A dismissed
review stops counting when it is dismissed. An approval counts only on the exact
head (CONTRIBUTING.md, How PRs merge), while a reviewer's change request stands
until that reviewer reviews again or it is dismissed, on any head, as CONTRIBUTING.md
asks: on the head it puts the pull request with its author, and on an earlier head it
holds the pull request in `awaiting-review` until that reviewer looks again.
`scripts/queue/preflight.py` checks this for every reviewer; while Codex is off it
also blocks on each Codex change request on an earlier head until it is dismissed,
and then lists it as a hand check unless its dismissal record says it requested no
changes. GitHub takes a merging pull request out of the queue a
second before it merges it; the pull request stays `in-merge-queue` until the merge.

The current depth of each stage is the open pull requests' live state: draft or
not, their merge-queue entry, and the required checks on their head as main's rules
list them, each read by the rules above (cancelled runs skipped, a run going after an
older pass reopening nothing), with the review state of that head worked out from
the timeline as above. A pull request with more than a hundred check runs on its head
keeps its rebuilt stage, since its required checks may be on a later page.
GitHub's own review decision is not used: main has no rule that dismisses an
approval when a new head is pushed, so it still reads approved after one. Rates and
dwell come from the rebuilt history. The report says how often the live and rebuilt
stages agree; they differ mostly for pull requests that moved between the two reads.

Approximations: only the `CI` workflow is followed (`source-diagnostics` and
`guard` are fast); a re-run of a failed build reads as pending from the original
run's creation; a push to a conflicting pull request triggers no CI and so is not
seen, which is why the live table counts conflicting pull requests per stage
instead of making a conflict a stage; heads pushed before the CI history read are
taken to have passed; GitHub moves a failed run's update time to when its pull request
closes, so a run counts as finished at most seven hours after it started (its longest
path is the six-hour build). The head a pull request opened with is that of its first CI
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
still running at its end, and is empty when fewer than half have ended.

**Filling is asked as added drain time.** A project-owned stage is filling when
the window's net arrivals added more than half an hour of work at the pace the
stage normally clears, and at least one whole pull request; without a baseline pace
it falls back to a rate margin.

**A stall is asked as survival.** A stage has stalled when over half of the spells
that began in it are still running at twice its normal median dwell, judged only
on cohorts of at least 20 spells.

**Cause.** Merges below 75% of the baseline are explained by the worst filling or
stalled project-owned stage, by fewer pull requests arriving, by both, or reported
as unexplained. Author-owned stages and drafts are reported and never blamed. A
stage that is building is reported even while merges hold. The same test is
replayed at the same hour on each of the last seven days to show whether the
diagnosis is stable.

## Beyond the stages

- **Where merged pull requests spent their time:** the hours that the pull
  requests merged in the last seven days spent in each stage, summed.
- **Approved, not queued:** open pull requests out of the queue whose head's CI
  passed and that have a standing approval of their exact head, by the first thing GitHub shows that
  stands between them and the queue under CONTRIBUTING.md and
  `scripts/queue/preflight.py`: a base other than `main` (a stack is queued from its
  top), a conflict, a change request still standing, approvals only from a workflow
  login (CONTRIBUTING.md asks for an approval attributable to a person), a CI run
  created more than six hours ago (preflight's limit), or mergeability GitHub has not
  worked out yet. While Codex is off, such an approval can stand in for Codex's
  verdict, but the report does not read what preflight also checks: the reviewer's
  write access and that they wrote none of the commits (CONTRIBUTING.md, How PRs merge).
- **Draft claims:** open drafts, how long since their last push, and the ready
  tasks they name by article id, which `next_task.py` skips; it also matches Lean
  declaration names, so this is a lower bound.
- **Who opens, approves and queues:** pull requests opened per author with what
  became of them, approvals per reviewer and merge-queue admissions per account,
  over seven days, and the longest stretches with no approval at all over fourteen
  days, the one still running and the one from the start of the fourteen days
  included.
- **Merge queue:** why pull requests left the queue, with how long they were
  queued, and the failed merge-group runs, most of which fail only because a pull
  request ahead of them broke the build.
- **Runway:** the ready tasks of `tasks.json` against the tasks that merged pull
  requests named on their `Tasks:` lines per day over the last seven complete days,
  leaving out graph-sync batches and pull requests naming more than 25 tasks. A
  rough model, not a forecast.
- **CI:** runs per day by event, the share that failed, run time, and from the
  sampled jobs the `build` job's time and how long jobs waited for a runner, over the
  window and baseline. Daily charts show whole days only, so neither the first day
  read nor today appears.

The tests (`scripts/test_pipeline_health.py`) build snapshots by hand and need no
network.
