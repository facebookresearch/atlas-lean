# ATLAS ci.yml v3.2 — paste package for Vivien

Two files change together, in ONE commit on `main` of facebookresearch/atlas-lean:

| Target path | New sha256 | Size | Replaces (current main blob sha256) |
|---|---|---|---|
| `.github/workflows/ci.yml` | `9e7df230196eb6e38005517f8e407824a6a5052342d7c7fa9293739c82c795a7` | 33,946 B | `6b87530bc856400fee5046d10665bd03ada6ae5d152042a73ea70f1081d7f752` (v3.1) |
| `scripts/landing/test_merge_queue_checks.py` | `c671945662cce542850039a726f40e8abf87a1962d3ab90d14f79e0b4561a02d` | 11,145 B | `80857fbe30adee1e9ebd8baffb1044a5dcdd5e80bb1b4f6d523987cd72547c2a` |

The full new contents are the two files in this artifact: `ci.yml` and `test_merge_queue_checks.py`.

**What changes:** the jobs `repository integrity` (preflight) and `check the graph` (graph) take the same runner rule as `build`:
pushes and manual runs on `main` use the 16-core runner; merge groups and pull requests stay on `ubuntu-24.04`. Their
comments say so. The test now pins one runner rule for all three jobs. Nothing else changes.

**Commit message:**

```
CI: run repository integrity and the graph check on the 16-core runner for main

Pushes and manual runs on main now use the same runner rule as build for the
repository integrity and graph jobs, so main's required checks no longer queue
behind pull requests on the standard runner. Merge groups and pull requests stay
on ubuntu-24.04. The merge-queue checks test pins one runner rule for all three
jobs.
```

## Steps (one commit, in the browser editor)

1. Open the repository page on GitHub and press `.` (full stop). The browser editor (github.dev) opens on `main`.
   Check the branch shown at the bottom left is `main`.
2. Open `.github/workflows/ci.yml`. Select all (Ctrl/Cmd+A), delete, and paste the full contents of this
   artifact's `ci.yml`. Save (Ctrl/Cmd+S).
3. Open `scripts/landing/test_merge_queue_checks.py`. Select all, delete, and paste the full contents of this
   artifact's `test_merge_queue_checks.py`. Save.
4. Open the Source Control panel (the branch icon on the left). Exactly these two files should be listed as modified.
5. Paste the commit message above into the message box, then choose **Commit & Push** (to `main`).

The two files must land in the same commit: either file alone makes the `repository integrity` check fail until the
other lands.

**If the browser editor is not available:** use the classic file editor (pencil icon) for `ci.yml` first, commit to
`main`, then immediately the same for `test_merge_queue_checks.py`. Between the two commits `repository integrity`
fails; tell the coordinator, because the post-paste check expects one commit.

## After the paste

Install checks the landed commit: the two files equal the shas above, the parent is the previous `main`, and nothing
else changed. The reviewer then reads the landed commit at its exact sha.
