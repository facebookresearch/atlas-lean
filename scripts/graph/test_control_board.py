"""Tests of scripts/graph/control_board.py, the writer of the control board page. No network."""

import base64
import contextlib
import gzip
import hashlib
import io
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import control_board  # noqa: E402

PROGRESS = {"schema": "atlas-in-progress/v1", "indexed_through": "2026-12-16T12:00:00Z",
            "rows": [{"pr": 1, "author": "</script><script>alert(1)</script>"}], "merged": []}
TASKS = {"schema": "atlas-work-tasks/v1", "tasks": [], "nodes": []}


class ControlBoard(unittest.TestCase):
    def folder(self, files: dict) -> str:
        """A folder holding *files*: in-progress.json.gz gzipped, the others as plain JSON."""
        path = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name, content in files.items():
            data = json.dumps(content).encode()
            (path / name).write_bytes(gzip.compress(data) if name == "in-progress.json.gz" else data)
        return str(path)

    def made(self, files: dict) -> str:
        return control_board.page(control_board.TEMPLATE.read_text(encoding="utf-8"),
                                  control_board.snapshot(self.folder(files)))

    def test_the_snapshot_holds_both_files_and_the_policy_allows_only_the_page_script(self):
        html = self.made({"in-progress.json.gz": PROGRESS, "tasks.json.gz": TASKS})
        payload = json.loads(re.search(r'id="snapshot">(.*?)</script>', html, re.DOTALL).group(1))
        for key, content in (("in_progress", PROGRESS), ("tasks", TASKS)):
            self.assertEqual(json.loads(gzip.decompress(base64.b64decode(payload[key]))), content)
        script = re.search(r"<script>(.*?)</script>", html, re.DOTALL).group(1)
        digest = base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()
        self.assertIn(f"script-src 'sha256-{digest}';", html)
        self.assertIn("connect-src https://raw.githubusercontent.com;", html)
        # The data's text cannot end an element: the page has its two scripts' ends and no other.
        self.assertEqual(html.count("</script>"), 2)

    def test_a_missing_job_list_leaves_it_out_and_a_wrong_file_is_refused(self):
        with contextlib.redirect_stderr(io.StringIO()):
            html = self.made({"in-progress.json.gz": PROGRESS})
        self.assertNotIn('"tasks"', re.search(r'id="snapshot">(.*?)</script>', html, re.DOTALL).group(1))
        with self.assertRaises(SystemExit):
            self.made({"in-progress.json.gz": TASKS})

    def test_reads_and_decompression_stop_at_their_limits(self):
        folder = self.folder({"in-progress.json.gz": PROGRESS, "tasks.json.gz": TASKS})
        size = (Path(folder) / "in-progress.json.gz").stat().st_size
        with mock.patch.object(control_board, "MAX_READ", size - 1), self.assertRaisesRegex(SystemExit, "over"):
            control_board.snapshot(folder)
        # 100 kB of spaces gzip to a few hundred bytes: the decompression stops at its own limit.
        (Path(folder) / "in-progress.json.gz").write_bytes(gzip.compress(b" " * 100_000))
        with mock.patch.object(control_board, "MAX_JSON", 1000), self.assertRaisesRegex(SystemExit, "decompressed"):
            control_board.snapshot(folder)

    def test_without_a_snapshot_the_page_holds_no_data(self):
        out = Path(self.enterContext(tempfile.TemporaryDirectory())) / "board.html"
        with contextlib.redirect_stdout(io.StringIO()):
            control_board.main(["--out", str(out), "--no-snapshot"])
        html = out.read_text(encoding="utf-8")
        self.assertIn(control_board.SNAPSHOT, html)
        self.assertNotIn(control_board.HASH, html)


if __name__ == "__main__":
    unittest.main()
