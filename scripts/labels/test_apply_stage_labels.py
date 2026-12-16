"""Tests for scripts/labels/apply_stage_labels.py and .github/workflows/pr-stage-labels.yml, which runs it: the plan is
refused whole on any bad line, digest or cap, before any request; a missing label is never created; an issue is
never touched; a change already true is skipped; only the listed stage labels change; the output is counts only; and
the workflow runs only on a dispatch of main by the publisher, with its inputs reaching the script through the
environment alone."""

from __future__ import annotations

import hashlib
import importlib.util
import os
import re
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("apply_stage_labels", ROOT / "scripts" / "labels" / "apply_stage_labels.py")
labels = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(labels)
WORKFLOW = ROOT / ".github" / "workflows" / "pr-stage-labels.yml"
REPO = "facebookresearch/atlas-lean"


def digest(plan: str) -> str:
    return hashlib.sha256(plan.encode("utf-8")).hexdigest()


class FakeGitHub:
    """Answers the requests the script makes from a set of repository labels and {pull request: its labels}; records
    every request, and answers `fail` (a status) to the request whose method and path start `fail_on`."""

    def __init__(self, repo_labels=("awaiting-review", "awaiting-author", "ready-to-merge", "merging",
                                    "stage:merging"), pulls=None, fail_on=None, fail=403):
        self.repository = REPO
        self.repo_labels = set(repo_labels)
        self.pulls = {7: ["awaiting-review", "CLA Signed"], 9: []} if pulls is None else pulls
        self.calls: list[tuple[str, str, object]] = []
        self.fail_on, self.fail = fail_on, fail

    def request(self, method, path, body=None):
        self.calls.append((method, path, body))
        if self.fail_on and f"{method} {path}".startswith(self.fail_on):
            return self.fail, None
        prefix = f"/repos/{REPO}"
        if not path.startswith(prefix):
            return 404, None
        path = path[len(prefix):]
        if method == "GET" and path.startswith("/labels/"):
            return (200 if labels.urllib.parse.unquote(path[len("/labels/"):]) in self.repo_labels else 404), {}
        found = re.fullmatch(r"/pulls/(\d+)", path)
        if method == "GET" and found:
            pull = int(found[1])
            if pull not in self.pulls:
                return 404, None
            return 200, {"number": pull, "title": "never shown", "body": "never shown",
                         "labels": [{"name": name} for name in self.pulls[pull]]}
        found = re.fullmatch(r"/issues/(\d+)/labels(?:/(.+))?", path)
        if found and int(found[1]) in self.pulls:
            have = self.pulls[int(found[1])]
            if method == "POST" and found[2] is None:
                have.extend(name for name in body["labels"] if name not in have)
                return 200, []
            if method == "DELETE" and found[2] is not None:
                name = labels.urllib.parse.unquote(found[2])
                if name not in have:
                    return 404, None
                have.remove(name)
                return 200, []
        return 404, None


def run(plan: str, github, cap="10", sha=None, summary=None):
    env = {"PLAN": plan, "PLAN_SHA256": digest(plan) if sha is None else sha, "CAP": cap}
    if summary:
        env["GITHUB_STEP_SUMMARY"] = summary
    pauses = []
    status = labels.main(env, github, pauses.append)
    return status, pauses


class PlanTests(unittest.TestCase):
    def test_a_good_plan_parses_in_order(self):
        plan = "7 remove awaiting-review\n7 add ready-to-merge\n31 add stage:merging"
        self.assertEqual(labels.parse_plan(plan, digest(plan), "3"),
                         [(7, "remove", "awaiting-review"), (7, "add", "ready-to-merge"), (31, "add", "stage:merging")])
        self.assertEqual(labels.parse_plan("7 add merging", digest("7 add merging"), "1"), [(7, "add", "merging")])
        plan = "9999999 add merging"
        self.assertEqual(labels.parse_plan(plan, digest(plan), "1"), [(9999999, "add", "merging")])

    def test_the_dispatch_verbs_line_regex_is_this_one(self):
        # lbl-dispatch r2 (the lane's dispatch verb) writes lines that match exactly this; R4 compares the two.
        verb = re.compile(r"^[1-9][0-9]{0,6} (add|remove) (stage:)?(awaiting-review|awaiting-author|needs-maintainer|"
                          r"ready-to-merge|merging|awaiting-dependency|ongoing-review|ongoing-work)$")
        for line in ("7 add merging", "1234567 remove stage:ongoing-work", "12345678 add merging", "7 add stage: merging",
                     "07 add merging", "7 add CLA Signed", "7 add merging\n", "7 drop merging"):
            with self.subTest(line=line):
                ours = bool(labels.LINE.fullmatch(line)) and bool(labels.LABEL.fullmatch(line.split(" ")[-1]))
                self.assertEqual(ours, bool(verb.fullmatch(line)) and "\n" not in line)

    def test_a_final_newline_or_an_oversized_plan_is_refused(self):
        for plan in ("7 add merging\n", "7 add merging\n\n8 add merging"):
            with self.subTest(plan=plan), self.assertRaises(labels.Refused):
                labels.parse_plan(plan, digest(plan), "10")
        big = "\n".join(f"{n} add awaiting-dependency" for n in range(1000000, 1000000 + 2400))
        self.assertGreater(len(big), labels.MAX_PLAN_BYTES)
        with self.assertRaises(labels.Refused):
            labels.parse_plan(big, digest(big), "500")

    def test_every_stage_label_and_its_stage_form_and_nothing_else(self):
        for name in labels.STAGES:
            for label in (name, "stage:" + name):
                with self.subTest(label=label):
                    plan = f"5 add {label}"
                    self.assertEqual(labels.parse_plan(plan, digest(plan), "1"), [(5, "add", label)])
        self.assertEqual(len(labels.STAGES), 8)
        for label in ("CLA Signed", "cla-signed", "stage: merging", "Stage:merging", "stage:", "Merging", "area:graph",
                      "merging2", "stage:stage:merging", "bug"):
            with self.subTest(label=label):
                plan = f"5 add {label}"
                with self.assertRaises(labels.Refused):
                    labels.parse_plan(plan, digest(plan), "1")

    def test_a_bad_line_refuses_the_whole_plan(self):
        for line in ("05 add merging", "0 add merging", "-5 add merging", "5 set merging", "5  add merging",
                     " 5 add merging", "5 add merging ", "5\tadd\tmerging", "5 add", "add merging", "", "5 add merging\r",
                     "123456789 add merging", "#5 add merging"):
            with self.subTest(line=line):
                plan = "7 add merging\n" + line + "\n9 add merging"
                with self.assertRaises(labels.Refused):
                    labels.parse_plan(plan, digest(plan), "10")

    def test_a_repeated_pull_request_and_label_is_refused(self):
        for plan in ("7 add merging\n7 add merging", "7 add merging\n7 remove merging"):
            with self.subTest(plan=plan), self.assertRaises(labels.Refused):
                labels.parse_plan(plan, digest(plan), "10")
        plan = "7 add merging\n7 add stage:merging\n8 add merging"
        self.assertEqual(len(labels.parse_plan(plan, digest(plan), "10")), 3)

    def test_the_digest_must_match_exactly(self):
        plan = "7 add merging"
        for sha in ("", digest(plan).upper(), digest(plan)[:63], digest("7 add merging\n"), "x" * 64, digest(plan) + "0"):
            with self.subTest(sha=sha), self.assertRaises(labels.Refused):
                labels.parse_plan(plan, sha, "10")

    def test_the_cap(self):
        plan = "\n".join(f"{n} add merging" for n in range(1, 6))
        self.assertEqual(len(labels.parse_plan(plan, digest(plan), "5")), 5)
        for cap in ("4", "0", "", "05", "5.0", " 5", "501", "1000", "-1"):
            with self.subTest(cap=cap), self.assertRaises(labels.Refused):
                labels.parse_plan(plan, digest(plan), cap)
        big = "\n".join(f"{n} add merging" for n in range(1, 502))
        with self.assertRaises(labels.Refused):
            labels.parse_plan(big, digest(big), "500")
        self.assertEqual(labels.MAX_CAP, 500)

    def test_an_empty_plan_is_refused(self):
        for plan in ("", "\n"):
            with self.subTest(plan=plan), self.assertRaises(labels.Refused):
                labels.parse_plan(plan, digest(plan), "1")


class ApplyTests(unittest.TestCase):
    def test_a_refused_plan_makes_no_request_at_all(self):
        github = FakeGitHub()
        for plan, cap, sha in (("7 add CLA Signed", "1", None), ("7 add merging", "1", "0" * 64),
                               ("7 add merging\n8 add merging", "1", None)):
            with self.subTest(plan=plan):
                status, _ = run(plan, github, cap, sha)
                self.assertEqual(status, 1)
        self.assertEqual(github.calls, [])

    def test_changes_are_applied_and_true_ones_skipped(self):
        github = FakeGitHub()
        plan = "7 remove awaiting-review\n7 add ready-to-merge\n9 add awaiting-author\n9 remove merging\n7 add merging"
        with tempfile.TemporaryDirectory() as temp:
            summary = os.path.join(temp, "summary.md")
            status, pauses = run(plan, github, summary=summary)
            text = Path(summary).read_text()
        self.assertEqual(status, 0)
        self.assertEqual(github.pulls, {7: ["CLA Signed", "ready-to-merge", "merging"], 9: ["awaiting-author"]})
        self.assertIn("| `merging` | 1 | 1 | 0 |", text)  # added on #7; #9 never had it: skipped
        self.assertIn("| `awaiting-review` | 1 | 0 | 0 |", text)
        self.assertNotIn("never shown", text)
        self.assertNotIn("CLA Signed", text)
        # One POST a pull request for its additions, one DELETE a removal; a pause between two writes.
        writes = [(m, p) for m, p, _ in github.calls if m in ("POST", "DELETE")]
        self.assertEqual(writes, [("POST", f"/repos/{REPO}/issues/7/labels"),
                                  ("DELETE", f"/repos/{REPO}/issues/7/labels/awaiting-review"),
                                  ("POST", f"/repos/{REPO}/issues/9/labels")])
        self.assertEqual(pauses, [labels.PACE_SECONDS] * 2)
        # A second run of the same plan changes nothing.
        github.calls.clear()
        status, _ = run(plan, github)
        self.assertEqual(status, 0)
        self.assertEqual([m for m, _, _ in github.calls if m in ("POST", "DELETE")], [])

    def test_a_missing_label_is_never_created(self):
        github = FakeGitHub()
        status, _ = run("7 add needs-maintainer\n9 add merging", github)
        self.assertEqual(status, 3)
        self.assertNotIn("needs-maintainer", github.pulls[7])
        self.assertEqual(github.pulls[9], ["merging"])
        for method, path, body in github.calls:
            self.assertFalse(method == "POST" and "needs-maintainer" in (body or {}).get("labels", []))
            self.assertFalse(path.endswith("/labels") and method == "POST" and "/issues/" not in path)

    def test_an_issue_or_unknown_number_is_never_touched(self):
        github = FakeGitHub()
        status, _ = run("12 add merging\n9 add merging", github)
        self.assertEqual(status, 3)
        self.assertFalse(any("/issues/12/" in path for _, path, _ in github.calls))
        self.assertEqual(github.pulls[9], ["merging"])

    def test_other_labels_are_never_touched(self):
        github = FakeGitHub()
        run("7 remove awaiting-review", github)
        self.assertEqual(github.pulls[7], ["CLA Signed"])
        for method, path, body in github.calls:
            if method in ("POST", "DELETE"):
                self.assertNotIn("CLA", path + str(body))

    def test_a_github_refusal_stops_the_run(self):
        for fail_on, fail in ((f"POST /repos/{REPO}/issues/7", 403), (f"POST /repos/{REPO}/issues/7", 429),
                              (f"GET /repos/{REPO}/pulls/7", 500), (f"GET /repos/{REPO}/labels/", 401),
                              (f"DELETE /repos/{REPO}/issues/7", 403), (f"GET /repos/{REPO}/pulls/7", 0)):
            with self.subTest(fail_on=fail_on, fail=fail):
                github = FakeGitHub(fail_on=fail_on, fail=fail)
                status, _ = run("7 remove awaiting-review\n7 add merging\n9 add merging", github)
                self.assertEqual(status, 2)
                self.assertNotIn("merging", github.pulls[9])  # nothing after the stop

    def test_the_environment_needs_a_repository_and_a_token(self):
        plan = "7 add merging"
        for env in ({}, {"REPOSITORY": "a b", "GH_TOKEN": "t"}, {"REPOSITORY": REPO, "GH_TOKEN": ""}):
            with self.subTest(env=env):
                status = labels.main(dict(env, PLAN=plan, PLAN_SHA256=digest(plan), CAP="1"), None, lambda s: None)
                self.assertEqual(status, 1)


class WorkflowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = WORKFLOW.read_text(encoding="utf-8")
        cls.code = [line for line in cls.text.splitlines() if not line.lstrip().startswith("#")]

    def test_only_a_dispatch_runs_it(self):
        start = self.code.index("on:")
        events = [line.strip() for line in self.code[start + 1:] if re.match(r"  \S", line)]
        self.assertEqual(events[0], "workflow_dispatch:")
        top = [line for line in self.code if re.match(r"\S", line)]
        self.assertEqual(top, ["name: PR stage labels", "on:", "permissions: {}", "concurrency:", "jobs:"])
        self.assertEqual([line for line in self.code if re.match(r"  [a-z_]+:", line)
                          and self.code.index(line) < self.code.index("permissions: {}")], ["  workflow_dispatch:"])
        for event in ("pull_request", "push", "schedule", "workflow_run", "issue", "merge_group"):
            self.assertNotIn(event + ":", self.text)

    def test_only_main_and_the_publisher(self):
        self.assertIn("    if: github.ref == 'refs/heads/main' && github.actor == 'VivienCabannes' && "
                      "github.triggering_actor == 'VivienCabannes'\n", self.text)

    def test_the_permissions_are_minimal(self):
        self.assertIn("\npermissions: {}\n", self.text)
        job = self.text.split("\n    permissions:\n", 1)[1].split("\n    steps:\n", 1)[0]
        self.assertEqual(job.split("\n"), ["      contents: read", "      pull-requests: write"])
        self.assertEqual(self.text.count("permissions:"), 2)
        self.assertNotIn("secrets.", self.text)
        self.assertEqual(re.findall(r"\$\{\{ github\.token \}\}", self.text), ["${{ github.token }}"])

    def test_the_inputs_reach_the_script_through_the_environment_only(self):
        run = [line for line in self.code if line.strip().startswith("run:")]
        self.assertEqual(run, ["        run: python3 -I scripts/labels/apply_stage_labels.py"])
        uses = re.findall(r"\$\{\{ inputs\.(\w+) \}\}", self.text)
        self.assertEqual(uses, ["plan", "plan_sha256", "cap"])
        env = self.text.split("\n        env:\n", 1)[1].split("\n        run:", 1)[0].split("\n")
        self.assertEqual([line.split(":", 1)[0].strip() for line in env],
                         ["PLAN", "PLAN_SHA256", "CAP", "GH_TOKEN", "REPOSITORY"])

    def test_actions_are_pinned_and_only_mains_script_is_checked_out(self):
        actions = re.findall(r"uses: (\S+)", self.text)
        self.assertEqual(actions, ["actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1"])
        self.assertIn("persist-credentials: false", self.text)
        self.assertIn("sparse-checkout: scripts/labels/apply_stage_labels.py\n", self.text)
        self.assertNotIn("ref:", self.text)
        self.assertNotIn("pull_request", self.text.split("jobs:", 1)[1])

    def test_one_run_at_a_time_and_bounded(self):
        self.assertIn("concurrency:\n  group: pr-stage-labels\n  cancel-in-progress: false\n", self.text)
        self.assertIn("    timeout-minutes: 15\n", self.text)
        # The runner of ci.yml's main runs (push and dispatch), the event this workflow has.
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("github.ref == 'refs/heads/main' && '16-core-ubuntu'", ci)
        self.assertIn("    runs-on: 16-core-ubuntu\n", self.text)


if __name__ == "__main__":
    unittest.main()
