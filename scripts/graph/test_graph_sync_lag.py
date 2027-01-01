"""Tests for scripts/graph/graph_sync_lag.py: the planned pages a `Graph:` line names that have no Lean link yet."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "graph_sync_lag.py"
ENV = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
       "GIT_AUTHOR_EMAIL": "t@example.com", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}


def article(n: int) -> str:
    return f"af_{n:024x}"


class GraphSyncLag(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.git("init", "-q", "-b", "main")

    def git(self, *arguments: str) -> str:
        return subprocess.run(["git", *arguments], cwd=self.root, check=True, capture_output=True, text=True,
                              env=ENV).stdout.strip()

    def row(self, n: int, page: str, obj: bool = False, not_ready: bool = False) -> None:
        data = {"subject": [{"type": "generic", "uri": f"../../roadmap/{page}"}], "id": article(n)}
        if obj:
            data["object"] = [{"location": {"declaration": f"Ext.decl{n}"}}]
        if not_ready:
            data["extensions"] = {"org.autoform": {"not_ready": True}}
        path = self.root / "graph" / "links" / article(n)[3:5] / f"{article(n)}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(data))

    def commit(self, message: str) -> str:
        self.commits = getattr(self, "commits", 0) + 1
        (self.root / f"change-{self.commits}.txt").write_text(message + "\n")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def lag(self, *arguments: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(SCRIPT), *arguments], cwd=self.root, capture_output=True, text=True,
                              env=ENV)

    def history(self) -> str:
        """Rows of every kind, a nomination before the sync point, the point, then nominations after it; the base."""
        self.row(1, "A/one.md")
        self.row(2, "A/two.md", obj=True)
        self.row(3, "A/three.md", not_ready=True)
        self.row(4, "A/README.md")
        self.row(5, "A/five.md")
        self.row(6, "A/six.md")
        self.commit(f"Start\n\nGraph: {article(5)}")
        base = self.git("rev-parse", "HEAD")
        (self.root / "scripts").mkdir()
        (self.root / "scripts" / "graph-batch-resolved.txt").write_text(f"# header\nsynced {base} A cut's sync run.\n")
        self.commit("Record where the graph was synced")
        self.commit(f"State one and two\n\nGraph: {article(1)} {article(2)}")
        self.commit(f"Split three\n\nGraph: new {article(3)}\nPlace: Ext/Three -> A")
        self.commit(f"Link a folder\n\nGraph: {article(4)} {article(7)}")
        self.commit(f"Mention six in prose\n\ngraph: {article(6)}")
        return base

    def test_counts_planned_ready_pages_a_graph_line_names_after_the_sync_point(self) -> None:
        base = self.history()
        date = self.git("log", "-n", "1", "--format=%cs", base)
        result = self.lag("--ids")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            f"graph sync lag: 1 planned pages named by a Graph: line since {base[:12]} ({date}, synced line) have no "
            "Lean link", article(1)])
        self.assertEqual(result.stderr, "")

    def test_a_newer_batch_trailer_moves_the_sync_point(self) -> None:
        self.history()
        through = self.git("rev-parse", "HEAD")
        self.commit(f"Sync the graph with the Lean merged up to {through[:12]}\n\nGraph-sync-base: {through}\n"
                    f"Graph-sync-through: {through}")
        self.commit(f"State six\n\nGraph: {article(6)}")
        date = self.git("log", "-n", "1", "--format=%cs", through)
        result = self.lag("--ids")
        self.assertEqual(result.stdout.splitlines(), [
            f"graph sync lag: 1 planned pages named by a Graph: line since {through[:12]} ({date}, last batch) have "
            "no Lean link", article(6)])

    def test_rev_reads_an_earlier_state(self) -> None:
        base = self.history()
        first = self.git("rev-parse", "HEAD~3")
        result = self.lag("--rev", first)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f"graph sync lag: 1 planned pages named by a Graph: line since {base[:12]}", result.stdout)
        result = self.lag("--rev", self.git("rev-parse", "HEAD~4"))
        self.assertIn("graph sync lag: 0 planned pages", result.stdout)

    def test_no_sync_point_and_an_unreadable_rev(self) -> None:
        self.row(1, "A/one.md")
        self.commit(f"Start\n\nGraph: {article(1)}")
        result = self.lag()
        self.assertEqual((result.returncode, result.stdout),
                         (0, "graph sync lag: no sync point (no synced line and no Graph-sync-through: trailer on this "
                             "history)\n"))
        result = self.lag("--rev", "no-such-rev")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("no-such-rev is no commit git can read", result.stderr)


if __name__ == "__main__":
    unittest.main()
