#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Tests for the readiness metric of scripts/metrics/llm_metrics.py; a fake Claude CLI stands in for the judge."""
from __future__ import annotations

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest import mock
from urllib.parse import urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent))
import llm_metrics as lm  # noqa: E402

SCRIPTS = Path(__file__).resolve().parent

# Answers like a judge or reviewer session: stream-json with an init record, one tool use and a result. It exits
# with status 2 if the runner does not pass the read-only flags, so the tests also pin the command line.
FAKE_CLAUDE = r'''#!/usr/bin/env python3
import json, os, re, sys, time
argv = sys.argv[1:]
if "--version" in argv:
    print("9.9.9 (Claude Code)")
    sys.exit(0)
option = lambda name: argv[argv.index(name) + 1]
for flag, value in (("--permission-mode", "dontAsk"), ("--output-format", "stream-json")):
    if option(flag) != value:
        sys.exit(2)
web = "WebFetch" in option("--tools").split(",")
allowed = option("--allowedTools") if "--allowedTools" in argv else None
if allowed != ("WebFetch,WebSearch" if web else None) or not {"--safe-mode", "--restricted"} <= set(argv):
    sys.exit(2)
json.loads(option("--json-schema"))
prompt = open(option("--system-prompt-file"), encoding="utf-8").read()
message = sys.stdin.read()
n = re.search(r"Target (\d+) of", message).group(1)
atlas = re.search(r"Pins: ATLAS ([0-9a-f]{40})", message).group(1)
counter = os.path.join(os.environ["FAKE_STATE"], "calls-" + n)
calls = int(open(counter).read()) + 1 if os.path.exists(counter) else 1
open(counter, "w").write(str(calls))
mode = os.environ.get("FAKE_MODE", "good")
if mode == "sleep":
    time.sleep(30)
link = "https://github.com/facebookresearch/atlas-lean/blob/%s/MathlibExt/Foo.lean#L1-L3" % atlas
if mode == "unpinned-once" and calls == 1:
    link = link.replace(atlas, "0" * 40)
row = {"statement": "wrapper", "effort": "major", "outside": "none_found", "confidence": "medium",
       "ready": "Existing vocabulary covers the objects.", "statement_gap": "A bookkeeping wrapper is missing.",
       "blocker": "The main estimate is not formalized.", "next": "State the estimate as a theorem first.",
       "links": [{"label": "Foo", "url": link}]}
row.update(json.loads(os.environ.get("FAKE_ROWS", "{}")).get(n, {}))
if "independent reviewer" in prompt:
    answer = {"verdict": os.environ.get("FAKE_VERDICT", "accept"),
              "why": "Source delta: the cited file now defines the needed model."}
    if answer["verdict"] == "reject":
        answer["row"] = dict(row, **json.loads(os.environ.get("FAKE_REJECT_ROW", "{}")))
else:
    answer = row
use = {"name": "Read", "input": {"file_path": "atlas/MathlibExt/Foo.lean"}}
if mode == "outside":
    use = {"name": "Read", "input": {"file_path": "/etc/hostname"}}
if mode == "webfetch-stack":
    use = {"name": "WebFetch", "input": {"url": "https://github.com/leanprover-community/mathlib4/blob/master/A.lean"}}
events = [{"type": "system", "subtype": "init", "claude_code_version": "9.9.9", "model": option("--model"),
           "cwd": os.getcwd(), "tools": option("--tools").split(",") + ["StructuredOutput"],
           "additional_directories": []},
          {"type": "assistant", "message": {"content": [dict(type="tool_use", **use)]}},
          {"type": "result", "subtype": "success", "is_error": False, "structured_output": answer,
           "total_cost_usd": 0.5, "num_turns": 2}]
lines = [json.dumps(event) for event in events]
if mode == "malformed":
    lines.insert(1, '{"type": "assistant", "message": ')
if mode == "fail-once" and calls == 1:
    print(json.dumps({"type": "result", "subtype": "error", "is_error": True, "total_cost_usd": 0.25}))
    sys.exit(1)
print("\n".join(lines))
'''

FOO = "theorem foo : True := trivial\n-- two\n-- three\n-- four\n"


def git(repo: Path, *args: str) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.com", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@example.com")
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True,
                          env=env).stdout.strip()


def commit(repo: Path, files: dict[str, str], message: str = "c") -> str:
    for name, text in files.items():
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_text(text, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-qm", message)
    return git(repo, "rev-parse", "HEAD")


class ReadinessTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.deps, heads = {}, {}
        for name, folder in (("mathlib", "Mathlib"), ("cslib", "Cslib"), ("physlib", "Physlib")):
            repo = self.root / name
            repo.mkdir()
            git(repo, "init", "-q")
            heads[name] = commit(repo, {f"{folder}/A.lean": "theorem a : True := trivial\n"})
            self.deps[name] = repo
        manifest = {"version": "1.1.0", "packages": [
            {"name": "mathlib", "rev": heads["mathlib"], "url": "https://github.com/leanprover-community/mathlib4"},
            {"name": "cslib", "rev": heads["cslib"], "url": "https://github.com/leanprover/cslib.git"},
            {"name": "Physlib", "rev": heads["physlib"], "url": "https://github.com/example/PhysFork"}]}
        self.atlas = self.root / "atlas"
        self.atlas.mkdir()
        git(self.atlas, "init", "-q")
        self.first = commit(self.atlas, {
            "MathlibExt/Foo.lean": FOO, "WantedExt/Bar.lean": "theorem bar : True := trivial\n",
            "scripts/x.py": "print()\n", "blueprint/b.md": "notes\n",
            "lake-manifest.json": json.dumps(manifest), "lean-toolchain": "leanprover/lean4:v4.36.0\n"})
        self.fake = self.root / "claude"
        self.fake.write_text(FAKE_CLAUDE, encoding="utf-8")
        self.fake.chmod(0o755)
        self.state = self.root / "state"
        self.state.mkdir()
        self.runs = 0

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def prepare(self, previous: Path | None = None) -> Path:
        self.runs += 1
        run = self.root / f"run{self.runs}"
        lm.main(["readiness", "prepare", "--repo", str(self.atlas), "--run-dir", str(run),
                 *[item for name, repo in self.deps.items() for item in (f"--{name}", str(repo))],
                 *(["--previous", str(previous)] if previous else [])])
        return run

    def judge(self, run: Path, *extra: str, command: str = "judge", **env: str) -> None:
        with mock.patch.dict(os.environ, {"FAKE_STATE": str(self.state), **env}):
            lm.main(["readiness", command, "--run-dir", str(run), "--label", "t", "--claude", str(self.fake),
                     "--jobs", "8", *extra])

    def report(self, run: Path, *extra: str) -> dict:
        lm.main(["readiness", "report", "--run-dir", str(run), "--label", "t", *extra])
        return json.loads((run / "reports" / "t" / "scores.json").read_text(encoding="utf-8"))

    def report_at(self, run: Path) -> dict:
        lm.main(["readiness", "report", "--run-dir", str(run), "--label", "t"])
        return json.loads((run / "reports" / "t" / "scores.json").read_text(encoding="utf-8"))

    def test_web_off_by_default_and_partial_scopes(self) -> None:
        run = self.prepare()
        self.judge(run, "--targets", "2")
        self.assertTrue((run / "judges" / "t" / "02.json").is_file())
        protocol = json.loads((run / "judges" / "t" / "protocol.json").read_text(encoding="utf-8"))
        self.assertEqual((protocol["web"], protocol["tools"]), (False, list(lm.RD_TOOLS)))
        prompt = (run / "judges" / "t" / "system-prompt.md").read_text(encoding="utf-8")
        self.assertIn("no web access", prompt)
        targets = lm.rd_load_targets(lm.RD_DIR / "targets.json")
        self.assertIn("not public", lm.rd_target_text(targets[1], 89))   # target 2 has scope_public false
        self.assertNotIn("not public", lm.rd_target_text(targets[0], 89))

    def complete_run(self) -> tuple[Path, Path]:
        run = self.prepare()
        self.judge(run, "--web")
        self.report(run, "--require-complete")
        return run, run / "reports" / "t" / "scores.json"

    def manifest(self, run: Path) -> dict:
        return json.loads((run / "manifest.json").read_text(encoding="utf-8"))

    def test_targets_file(self) -> None:
        targets = lm.rd_load_targets(lm.RD_DIR / "targets.json")
        self.assertEqual(len(targets), 89)
        for target in targets:   # public sources only: the repository's public-reference check scans the file
            for link in [*target["sources"], *target.get("references", [])]:
                self.assertIn(urlsplit(link["url"]).scheme, ("http", "https"), link)
        kinds = ("refereed (", "preprint (", "announcement (", "book (", "thesis (", "Lean proof (",
                 "certified (")
        for target in targets:
            self.assertTrue(target["status"].startswith(kinds), target["id"])
        claimed = json.loads((lm.RD_DIR / "claimed.json").read_text(encoding="utf-8"))
        self.assertTrue(claimed)
        self.assertTrue({entry["id"] for entry in claimed}.isdisjoint(target["id"] for target in targets))
        for entry in claimed:   # listed for the record, never judged or counted
            self.assertFalse({"n", "kind"} & set(entry), entry["id"])
            self.assertTrue(entry["status"].endswith("; not independently checked"), entry["id"])
        rubric = (lm.RD_DIR / "RUBRIC.md").read_text(encoding="utf-8")
        for labels in lm.RD_LABELS.values():
            for label in labels:
                self.assertIn(f"`{label}`", rubric)

    def test_prepare_freezes_only_permitted_sources(self) -> None:
        run = self.prepare()
        frozen = run / "source" / "atlas"
        self.assertTrue((frozen / "MathlibExt" / "Foo.lean").is_file())
        self.assertTrue((frozen / "lake-manifest.json").is_file())
        self.assertFalse((frozen / "scripts").exists())
        self.assertFalse((frozen / "blueprint").exists())
        self.assertTrue((run / "source" / "mathlib" / "Mathlib" / "A.lean").is_file())
        manifest = self.manifest(run)
        self.assertEqual(manifest["pins"]["atlas"], self.first)
        self.assertEqual(manifest["pins"]["lean"], "leanprover/lean4:v4.36.0")
        self.assertEqual(manifest["repos"]["example/physfork"], "physlib")   # taken from lake-manifest.json
        self.assertEqual((run / "runner" / "preparer.py").read_bytes(), lm.RUNNER_BYTES)
        with self.assertRaisesRegex(ValueError, "exists"):
            lm.main(["readiness", "prepare", "--repo", str(self.atlas), "--run-dir", str(run),
                     *[item for name, repo in self.deps.items() for item in (f"--{name}", str(repo))]])

    def test_prepare_refuses_another_dependency_commit(self) -> None:
        commit(self.deps["cslib"], {"Cslib/B.lean": "theorem b : True := trivial\n"})
        with self.assertRaisesRegex(ValueError, "--cslib must be checked out"):
            self.prepare()

    def test_judge_and_report(self) -> None:
        run, path = self.complete_run()
        scores = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual((scores["status"], len(scores["rows"]), scores["summary"]["effort"]),
                         ("complete", 89, {"major": 89}))
        self.assertEqual((scores["cost_usd"], scores["attempts"], scores["attempts_without_cost"]), (44.5, 89, 0))
        self.assertEqual((scores["cli_version"], scores["web"]), ("9.9.9 (Claude Code)", True))
        self.assertEqual(scores["rows"][0]["title"], lm.rd_load_targets(lm.RD_DIR / "targets.json")[0]["title"])
        line = json.loads((run / "reports" / "t" / "board-line.json").read_text(encoding="utf-8"))
        self.assertEqual((line["status"], line["theorems"], line["atlas"], line["effort_level"],
                          line["attempts_without_cost"]), ("complete", 89, self.first, "max", 0))
        self.assertIsInstance(line["t"], int)
        prompt = (run / "judges" / "t" / "system-prompt.md").read_text(encoding="utf-8")
        self.assertIn("atlas-readiness-v2", prompt)
        # Rerunning resumes: nothing is judged twice.
        self.judge(run, "--web")
        self.assertEqual((self.state / "calls-1").read_text(), "1")
        # A finished run can be moved: its saved answers still hold.
        moved = self.root / "moved-run"
        run.rename(moved)
        self.assertEqual(len(self.report_at(moved)["rows"]), 89)

    def test_every_attempt_keeps_its_transcript_and_cost(self) -> None:
        run = self.prepare()
        self.judge(run, "--targets", "1,2", FAKE_MODE="unpinned-once")
        out = run / "judges" / "t"
        saved = json.loads((out / "01.json").read_text(encoding="utf-8"))
        self.assertEqual((saved["attempt"], saved["transcript"]), (2, "01.attempt-2.transcript.jsonl"))
        self.assertTrue((out / "01.attempt-1.transcript.jsonl").is_file())
        log = [json.loads(line) for line in (out / "01.attempts.jsonl").read_text(encoding="utf-8").splitlines()]
        self.assertIn("frozen atlas commit", log[0]["outcome"])
        self.assertEqual([entry["outcome"] for entry in log][1:], ["accepted"])
        with self.assertRaisesRegex(SystemExit, "Incomplete"):
            self.report(run, "--require-complete")
        self.assertEqual(self.report(run)["cost_usd"], 2.0)   # two attempts for each target, all counted

    def test_failed_and_timed_out_attempts_count(self) -> None:
        run = self.prepare()
        limits = ("--timeout", "2", "--retries", "1")
        self.judge(run, "--targets", "3", *limits, FAKE_MODE="fail-once")
        out = run / "judges" / "t"
        self.assertEqual(json.loads((out / "03.json").read_text(encoding="utf-8"))["attempt"], 2)
        with self.assertRaisesRegex(RuntimeError, "timed out"):
            self.judge(run, "--targets", "4", *limits, FAKE_MODE="sleep")
        self.assertTrue((out / "04.attempt-2.transcript.jsonl").is_file())
        # A rerun numbers its attempts after the earlier ones instead of overwriting them.
        self.judge(run, "--targets", "4", *limits)
        self.assertEqual(json.loads((out / "04.json").read_text(encoding="utf-8"))["attempt"], 3)
        scores = self.report(run)
        self.assertEqual((scores["cost_usd"], scores["attempts"], scores["attempts_without_cost"]), (1.25, 5, 2))

    def test_rejected_sessions(self) -> None:
        run = self.prepare()
        for mode, message in (("outside", "outside the frozen sources"), ("malformed", "malformed event line"),
                              ("webfetch-stack", "from the web instead of the frozen copy")):
            with self.subTest(mode=mode):
                with self.assertRaisesRegex(RuntimeError, "1 targets lack a valid answer"):
                    self.judge(run, "--targets", "1", "--retries", "0", "--web", FAKE_MODE=mode)
                errors = json.loads((run / "judges" / "t" / "errors.json").read_text(encoding="utf-8"))
                self.assertIn(message, errors["failures"][0]["error"])
                self.assertFalse((run / "judges" / "t" / "01.json").exists())

    def test_report_rechecks_saved_answers(self) -> None:
        run = self.prepare()
        self.judge(run, "--targets", "1,2")
        out = run / "judges" / "t"
        saved = json.loads((out / "01.json").read_text(encoding="utf-8"))
        saved["answer"]["effort"] = "small"                           # edited after the session
        (out / "01.json").write_text(json.dumps(saved), encoding="utf-8")
        (out / "02.attempt-1.transcript.jsonl").unlink()            # transcript gone
        scores = self.report(run)
        self.assertEqual(scores["rows"], [])
        self.judge(run, "--targets", "1,2")                          # both are judged again
        self.assertEqual((self.state / "calls-1").read_text(), "2")
        self.assertEqual(len(self.report(run)["rows"]), 2)

    def moved_run(self) -> Path:
        _run, previous = self.complete_run()
        commit(self.atlas, {"MathlibExt/Foo.lean": FOO + "-- five\n"})
        run = self.prepare(previous)
        self.assertIn("MathlibExt/Foo.lean", (run / "source" / "CHANGES.txt").read_text(encoding="utf-8"))
        self.judge(run, FAKE_ROWS=json.dumps({"1": {"effort": "project"}}))
        with self.assertRaisesRegex(SystemExit, "1 moved"):
            self.report(run, "--require-complete")
        self.assertEqual(self.report(run)["status"], "incomplete")
        self.assertFalse((run / "reports" / "t" / "board-line.json").exists())
        return run

    def test_accepted_move_carries_its_reason(self) -> None:
        run = self.moved_run()
        self.judge(run, command="review", FAKE_ROWS=json.dumps({"1": {"effort": "project"}}))
        scores = self.report(run, "--require-complete")
        self.assertEqual(scores["rows"][0]["effort"], "project")
        self.assertIn("Source delta", scores["rows"][0]["change_note"])
        self.assertNotIn("change_note", scores["rows"][1])
        self.assertEqual(scores["cost_usd"], 45.0)   # this run's 89 judgments and one review

    def test_review_takes_the_judge_web_setting(self) -> None:
        run = self.moved_run()                                   # judged without --web
        with self.assertRaisesRegex(ValueError, "same --web"):
            self.judge(run, "--web", command="review", FAKE_ROWS=json.dumps({"1": {"effort": "project"}}))
        self.judge(run, command="review", FAKE_ROWS=json.dumps({"1": {"effort": "project"}}))
        review = run / "judges" / "t" / "review"
        protocol = json.loads((review / "protocol.json").read_text(encoding="utf-8"))
        self.assertEqual((protocol["web"], protocol["tools"]), (False, list(lm.RD_TOOLS)))
        self.assertIn("no web access", (review / "system-prompt.md").read_text(encoding="utf-8"))

    def test_review_binds_the_whole_row(self) -> None:
        run = self.moved_run()
        self.judge(run, command="review", FAKE_ROWS=json.dumps({"1": {"effort": "project"}}))
        # Re-judge target 1 with the same ratings but other text: the old review no longer covers it.
        (run / "judges" / "t" / "01.json").unlink()
        self.judge(run, "--targets", "1", FAKE_ROWS=json.dumps({"1": {"effort": "project",
                                                                     "blocker": "A different blocker text."}}))
        with self.assertRaisesRegex(SystemExit, "1 moved"):
            self.report(run, "--require-complete")

    def test_rejected_move_keeps_the_previous_rating(self) -> None:
        run = self.moved_run()
        self.judge(run, command="review", FAKE_VERDICT="reject", FAKE_ROWS=json.dumps({"1": {"effort": "project"}}),
                   FAKE_REJECT_ROW=json.dumps({"effort": "major"}))
        scores = self.report(run, "--require-complete")
        self.assertEqual(scores["rows"][0]["effort"], "major")
        self.assertNotIn("change_note", scores["rows"][0])

    def test_unchanged_pins_reuse_the_previous_score(self) -> None:
        _run, previous = self.complete_run()
        run = self.prepare(previous)
        scores = self.report(run, "--reuse-previous", "--require-complete")
        self.assertTrue(scores["reused_unchanged_pin"])
        self.assertEqual(scores["rows"], json.loads(previous.read_text(encoding="utf-8"))["rows"])
        broken = json.loads(previous.read_text(encoding="utf-8"))
        broken["rows"][0]["ready"] = "short"
        (self.root / "broken.json").write_text(json.dumps(broken), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "fails today's checks"):
            self.report(self.prepare(self.root / "broken.json"), "--reuse-previous")
        commit(self.atlas, {"MathlibExt/Foo.lean": FOO + "-- five\n"})
        moved = self.prepare(previous)
        with self.assertRaisesRegex(ValueError, "exactly these pins"):
            self.report(moved, "--reuse-previous")

    def test_label_must_be_a_simple_name(self) -> None:
        run = self.prepare()
        for label in (".", "..", ".hidden", "_x", "a/b"):
            with self.subTest(label=label), self.assertRaises(SystemExit), \
                    contextlib.redirect_stderr(io.StringIO()):
                lm.main(["readiness", "report", "--run-dir", str(run), f"--label={label}"])

    def test_label_keeps_its_protocol(self) -> None:
        run = self.prepare()
        self.judge(run, "--targets", "1")
        with self.assertRaisesRegex(ValueError, "use a new label"):
            self.judge(run, "--targets", "2", "--max-budget", "3")

    def test_previous_score_of_another_judge_is_refused(self) -> None:
        _run, previous = self.complete_run()
        other = json.loads(previous.read_text(encoding="utf-8"))
        other["model"] = "another-model"
        (self.root / "other.json").write_text(json.dumps(other), encoding="utf-8")
        run = self.prepare(self.root / "other.json")
        with self.assertRaisesRegex(ValueError, "another judge"):
            self.judge(run, "--targets", "1")

    def test_run_rejects_changed_sources_or_runner(self) -> None:
        _run, previous = self.complete_run()
        commit(self.atlas, {"MathlibExt/Foo.lean": FOO + "-- five\n"})
        run = self.prepare(previous)
        lm.rd_verify_run(run)
        changes = (run / "source" / "CHANGES.txt").read_text(encoding="utf-8")
        for change, message in ((lambda: (run / "source" / "CHANGES.txt").write_text("x\n"), "CHANGES.txt changed"),
                                (lambda: (run / "source" / "NOTES.md").write_text("x\n"), "did not write"),
                                (lambda: (run / "source" / "atlas" / "MathlibExt" / "Foo.lean").write_text("x\n"),
                                 "frozen atlas sources changed")):
            with self.subTest(message=message):
                change()
                with self.assertRaisesRegex(ValueError, message):
                    lm.rd_verify_run(run)
                (run / "source" / "NOTES.md").unlink(missing_ok=True)
                (run / "source" / "CHANGES.txt").write_text(changes, encoding="utf-8")
        manifest = self.manifest(run)
        manifest["runner_sha256"] = "0" * 64
        (run / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "preparer.py"):
            lm.rd_verify_run(run)

    def test_row_problems(self) -> None:
        run = self.prepare()
        manifest = self.manifest(run)
        pins, repos, source = manifest["pins"], manifest["repos"], run / "source"
        url = f"https://github.com/facebookresearch/atlas-lean/blob/{pins['atlas']}/MathlibExt/Foo.lean"
        good = {"statement": "native", "effort": "existing", "outside": "none_found", "confidence": "high",
                "ready": "x" * 16, "statement_gap": "x" * 16, "blocker": "x" * 16, "next": "x" * 16,
                "links": [{"label": "Foo", "url": url + "#L1C3-L4C9"}, {"label": "paper", "url": "https://arxiv.org/x"}]}
        self.assertEqual(lm.rd_row_problems(good, pins, source, repos), [])
        mathlib = f"https://github.com/leanprover-community/mathlib4/blob/{pins['mathlib']}/Mathlib/A.lean#L1"
        self.assertEqual(lm.rd_row_problems(dict(good, links=[{"label": "A", "url": mathlib}]), pins, source,
                                            repos), [])
        unpinned = url.replace(pins["atlas"], "main")
        cases = {
            "effort existing requires": dict(good, statement="wrapper"),
            "lines 1-9 are outside": dict(good, links=[{"label": "Foo", "url": url + "#L1-L9"}]),
            "frozen atlas commit": dict(good, links=[{"label": "Foo", "url": unpinned}]),
            "frozen atlas commit (www)": dict(good, links=[{"label": "Foo", "url": unpinned.replace(
                "//github.com", "//www.github.com")}]),
            "frozen atlas commit (blame)": dict(good, links=[{"label": "Foo", "url": unpinned.replace("/blob/",
                                                                                                    "/blame/")}]),
            "frozen physlib commit": dict(good, links=[{"label": "P", "url": "https://github.com/HEPLean/PhysLean/"
                                                                            "blob/master/A.lean"}]),
            "frozen physlib commit (fork)": dict(good, links=[{"label": "P", "url": "https://raw.githubusercontent."
                                                                                  "com/example/PhysFork/main/A"}]),
            "not a mirror": dict(good, links=[{"label": "d", "url": "https://leanprover-community."
                                                                    "github.io/mathlib4_docs/A.html"}]),
            "not a mirror (api)": dict(good, links=[{"label": "d", "url": "https://api.github.com/repos/"
                                                                          "leanprover/cslib/contents/A.lean"}]),
            "not a mirror (jsdelivr)": dict(good, links=[{"label": "d", "url": "https://cdn.jsdelivr.net/gh/"
                                                                               "leanprover-community/mathlib4@x/A"}]),
            "no such file": dict(good, links=[{"label": "x", "url": url.replace("Foo", "Nope")}]),
            "leaves the atlas": dict(good, links=[{"label": "x", "url": url.replace("MathlibExt/Foo.lean",
                                                                                    "../mathlib/Mathlib/A.lean")}]),
            "needs a pinned stack link with a line range": dict(good, links=[{"label": "Foo", "url": url}]),
            "at least 16": dict(good, blocker="short"),
            "one to six": dict(good, links=[]),
            "plain http": dict(good, links=[{"label": "x", "url": "https://user:pw@example.com/"}]),
            "unexpected fields": dict(good, extra="x"),
            "must be one of": dict(good, effort=["existing"]),
        }
        for expected, row in cases.items():
            with self.subTest(expected=expected):
                self.assertIn(expected.split(" (")[0], "; ".join(lm.rd_row_problems(row, pins, source, repos)))

    def test_trace_validation(self) -> None:
        run = self.prepare()
        manifest = self.manifest(run)
        context = types.SimpleNamespace(run=run, model="m", cli_version="9.9.9 (Claude Code)",
                                        tools=(*lm.RD_TOOLS, *lm.RD_WEB_TOOLS), repos=manifest["repos"])
        init = {"type": "system", "subtype": "init", "claude_code_version": "9.9.9", "model": "m",
                "cwd": str((run / "source").resolve()), "tools": ["Read", "Grep", "Glob", "StructuredOutput"],
                "additional_directories": []}

        def use(name: str, **arguments: str) -> dict:
            return {"type": "assistant", "message": {"content": [{"type": "tool_use", "name": name,
                                                                  "input": arguments}]}}

        def check(*events: dict, **changes: object) -> None:
            lm.rd_validate_trace([dict(init, **changes), *events], context)

        check(use("Read", file_path="atlas/MathlibExt/Foo.lean"), use("Grep", pattern="foo", path="mathlib"),
              use("Glob", pattern="**/*.lean"), use("WebFetch", url="https://arxiv.org/abs/1234.5678"))
        for events, changes, message in (
                ((use("Read", file_path="/etc/hostname"),), {}, "outside the frozen"),
                ((use("Glob", pattern="../**/*.json"),), {}, "pattern leaves"),
                ((use("Bash", command="ls"),), {}, "unauthorized tool"),
                ((use("WebFetch", url="https://raw.githubusercontent.com/leanprover/cslib/main/A.lean"),), {},
                 "from the web"),
                ((use("WebFetch", url="https://loogle.lean-lang.org/?q=Nat.add_comm"),), {}, "from the web"),
                ((), {"model": "other"}, "differ from the protocol"),
                ((), {"claude_code_version": "1.0.0"}, "CLI version"),
                ((), {"additional_directories": [str(run.parent)]}, "overlapping the run")):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                check(*events, **changes)

    def test_command_line_starts(self) -> None:
        result = subprocess.run([sys.executable, str(SCRIPTS / "llm_metrics.py"), "readiness", "--help"],
                                capture_output=True, text=True, check=True)
        self.assertIn("prepare", result.stdout)


if __name__ == "__main__":
    unittest.main()
