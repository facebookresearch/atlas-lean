#!/usr/bin/env python3
"""check_copyright.py --all in a sparse checkout, run in tiny throwaway repositories.

Each test builds its own git repository under a temporary directory and runs the script there with a
rebuilt environment: its own HOME, TMPDIR and git configuration files, no system or global git
configuration, no remotes and no templates, and network tools on PATH that fail and are checked
unused. The real repository is never scanned.

Run with: python3 -m unittest discover -s scripts -p test_check_copyright_sparse.py
"""

from __future__ import annotations

import hashlib
import importlib.util
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPT = Path(__file__).resolve().parent / "check_copyright.py"
GIT_BIN = shutil.which("git")
# The fixtures' own Git calls only make and inspect tiny local repositories, so they work on a Git
# without --no-lazy-fetch: no transport is allowed (protocol.allow=never and, in the environment, an
# empty GIT_ALLOW_PROTOCOL) and GIT_NO_LAZY_FETCH=1 is set. Reading a blob the test checks keeps
# --no-lazy-fetch (STRICT_GIT).
GIT = ["git", "--no-replace-objects", "-c", "protocol.allow=never", "-c", "core.hooksPath=/dev/null",
       "-c", "core.fsmonitor=false", "-c", "commit.gpgsign=false"]
STRICT_GIT = GIT[:1] + ["--no-lazy-fetch"] + GIT[1:]
REFUSED = "skip-worktree file absent from the working tree; its index entry could not be read as UTF-8 text"
BODY = "import Mathlib\n\ndef x : Nat := 1\n"
APACHE = "/-\nCopyright 2026 The Formal Conjectures Authors.\n\nLicensed under the Apache License, Version 2.0.\n-/\n"
NETWORK = ("curl", "wget", "ssh", "scp", "nc")


def load_script():
    spec = importlib.util.spec_from_file_location("check_copyright", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CC = load_script()


def git_has_no_lazy_fetch() -> bool:
    """Whether the git these tests use knows --no-lazy-fetch (a local probe that runs no command)."""
    if not GIT_BIN:
        return False
    env = {"PATH": "/usr/bin:/bin", "HOME": tempfile.gettempdir(), "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_ALLOW_PROTOCOL": "", "GIT_NO_LAZY_FETCH": "1"}
    return subprocess.run([GIT_BIN, "--no-lazy-fetch", "version"], env=env, capture_output=True,
                          timeout=20).returncode == 0


# On a Git without --no-lazy-fetch the check refuses to read left-out files from the index, by design.
# The tests that read such files then assert that refusal (assert_refused) instead of the content checks,
# which only a Git with the option can make.
GIT_HAS_NO_LAZY_FETCH = git_has_no_lazy_fetch()
META = CC.META + "\n" + BODY


@unittest.skipUnless(GIT_BIN, "needs git")
class SparseCopyrightTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-copyright-sparse-")).resolve()
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.bin = self.tmp / "bin"
        for name in ("bin", "home", "tmp", "gh"):
            (self.tmp / name).mkdir()
        (self.bin / "git").symlink_to(GIT_BIN)
        self.network_log = self.tmp / "network.log"
        for name in NETWORK:
            stub = self.bin / name
            stub.write_text(f"#!/bin/sh\necho \"$0 $*\" >> {self.network_log}\nexit 97\n")
            stub.chmod(stub.stat().st_mode | stat.S_IXUSR)
        (self.tmp / "gitconfig").write_text("")
        self.env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "HOME": str(self.tmp / "home"),
            "TMPDIR": str(self.tmp / "tmp"),
            "GH_CONFIG_DIR": str(self.tmp / "gh"),
            "LC_ALL": "C",
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": str(self.tmp / "gitconfig"),
            "GIT_CEILING_DIRECTORIES": str(self.tmp),
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_ALLOW_PROTOCOL": "",
            "GIT_NO_LAZY_FETCH": "1",
            "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
            "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid",
        }
        self.repo = self.tmp / "repo"
        self.repo.mkdir()
        self.git("init", "-q", "--template=")
        self.assertEqual(self.git("remote"), "")

    def tearDown(self) -> None:
        self.assertFalse(self.network_log.exists(), "a network tool was called")

    def git(self, *args: str, input: bytes | None = None) -> str:
        done = subprocess.run(GIT + list(args), cwd=self.repo, env=self.env, input=input,
                              capture_output=True, timeout=60)
        self.assertEqual(done.returncode, 0, done.stderr.decode())
        return done.stdout.decode().strip()

    def write(self, path: str, text: str) -> None:
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def commit(self, files: dict[str, str]) -> None:
        for path, text in files.items():
            self.write(path, text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")

    def hide(self, *paths: str) -> None:
        """Leave `paths` out of the working tree as skip-worktree entries."""
        self.git("update-index", "--skip-worktree", "--", *paths)
        for path in paths:
            (self.repo / path).unlink()

    def check(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-I", "-B", str(SCRIPT), *args], cwd=self.repo, env=self.env,
                              capture_output=True, text=True, timeout=60)

    def assert_refused(self, done: subprocess.CompletedProcess, hidden: list[str], listed: int,
                       index_before: str) -> None:
        """The check refused, nonzero, to read each left-out file, said so and counted it, wrote no
        index and materialized nothing. It claims nothing about their content."""
        self.assertEqual(done.returncode, 1, done.stderr)
        for path in hidden:
            self.assertIn(f"FAIL [copyright]: {path}: {REFUSED}\n", done.stderr)
            self.assertFalse((self.repo / path).exists(), path)
        self.assertIn(f"note [copyright]: {listed} file(s) listed ({len(hidden)} could not be read from the index).\n",
                      done.stderr)
        self.assertNotIn("(skip-worktree, read from the index)", done.stderr)
        self.assertNotIn("skip-worktree file(s) read from the index", done.stderr + done.stdout)
        self.assertEqual(self.index_digest(), index_before)

    def index_digest(self) -> str:
        return hashlib.sha256((self.repo / ".git" / "index").read_bytes()).hexdigest()

    def test_plain_repository_output_is_unchanged(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": APACHE + "\n" + BODY})
        done = self.check("--all")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, "ok [copyright]: 2 file(s) checked.\n")

    def test_sparse_checkout_reads_left_out_files_from_index(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META, "B/c.lean": APACHE + "\n" + BODY})
        self.git("sparse-checkout", "set", "--no-cone", "/*", "!/B/")
        self.assertFalse((self.repo / "B").exists())
        self.assertIn("S B/b.lean", self.git("ls-files", "-t"))
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean", "B/c.lean"], 3, before)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout,
                         "ok [copyright]: 3 file(s) checked (2 skip-worktree file(s) read from the index).\n")

    def test_visible_bad_header_fails_although_index_is_good(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META})
        self.hide("B/b.lean")
        self.write("A/a.lean", BODY)
        before = self.index_digest()
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: A/a.lean: missing copyright header\n", done.stderr)
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean"], 2, before)
        self.assertIn("note [copyright]: 2 file(s) listed (1 skip-worktree file(s) read from the index).",
                      done.stderr)

    def test_hidden_bad_header_fails_from_index(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": "/-! module doc -/\n" + BODY})
        self.hide("B/b.lean")
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean"], 2, before)
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: B/b.lean: missing copyright header (skip-worktree, read from the index)",
                      done.stderr)

    def test_hidden_altered_meta_header_fails(self) -> None:
        altered = CC.META.replace("All rights reserved.\n", "") + "\n" + BODY
        self.commit({"B/b.lean": altered})
        self.hide("B/b.lean")
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean"], 1, before)
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/b.lean: Meta copyright header differs from the standard text", done.stderr)

    def test_present_skip_worktree_file_is_read_from_working_tree(self) -> None:
        self.commit({"B/b.lean": META, "B/c.lean": BODY})
        self.git("update-index", "--skip-worktree", "--", "B/b.lean", "B/c.lean")
        self.write("B/b.lean", BODY)   # bad on disk, good in the index
        self.write("B/c.lean", META)   # good on disk, bad in the index
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: B/b.lean: missing copyright header\n", done.stderr)
        self.assertNotIn("B/c.lean", done.stderr)
        self.assertNotIn("read from the index", done.stderr)

    def test_missing_ordinary_tracked_file_fails(self) -> None:
        self.commit({"A/a.lean": META, "A/gone.lean": META})
        (self.repo / "A" / "gone.lean").unlink()
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: A/gone.lean: tracked file is missing from the working tree", done.stderr)
        self.assertNotIn("Traceback", done.stderr)

    def test_fix_never_writes_left_out_file_or_index(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": BODY, "B/c.lean": APACHE + "\n" + BODY})
        self.hide("B/b.lean", "B/c.lean")
        self.write("A/new.lean", BODY)
        self.git("add", "A/new.lean")
        before = self.index_digest()
        done = self.check("--all", "--fix")
        if not GIT_HAS_NO_LAZY_FETCH:
            self.assert_refused(done, ["B/b.lean", "B/c.lean"], 4, before)
            self.assertTrue((self.repo / "A" / "new.lean").read_text().startswith(CC.META))
            self.assertEqual(self.git("show", ":B/c.lean"), (APACHE + "\n" + BODY).strip())
            return
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/b.lean: missing copyright header (skip-worktree, read from the index)", done.stderr)
        self.assertFalse((self.repo / "B" / "b.lean").exists())
        self.assertFalse((self.repo / "B" / "c.lean").exists())
        self.assertEqual(self.index_digest(), before)
        self.assertTrue((self.repo / "A" / "new.lean").read_text().startswith(CC.META))
        self.assertEqual(self.git("show", ":B/c.lean"), (APACHE + "\n" + BODY).strip())

    def test_third_party_header_is_kept_by_fix(self) -> None:
        self.commit({"A/apache.lean": APACHE + "\n" + BODY})
        done = self.check("--all", "--fix")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual((self.repo / "A" / "apache.lean").read_text(), APACHE + "\n" + BODY)

    def test_symlink_and_gitlink_entries_fail(self) -> None:
        self.commit({"A/a.lean": META})
        blob = self.git("hash-object", "-w", "--stdin", input=b"A/a.lean")
        head = self.git("rev-parse", "HEAD")
        self.git("update-index", "--add", "--cacheinfo", f"120000,{blob},B/link.lean")
        self.git("update-index", "--add", "--cacheinfo", f"160000,{head},B/sub.lean")
        self.git("update-index", "--skip-worktree", "--", "B/link.lean", "B/sub.lean")
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/link.lean: skip-worktree entry is not a regular file (mode 120000)", done.stderr)
        self.assertIn("B/sub.lean: skip-worktree entry is not a regular file (mode 160000)", done.stderr)

    def test_unmerged_missing_entry_fails(self) -> None:
        self.commit({"A/a.lean": META})
        blob = self.git("hash-object", "-w", "--stdin", input=META.encode())
        info = "".join(f"100644 {blob} {stage}\tB/u.lean\n" for stage in (1, 2, 3))
        self.git("update-index", "--index-info", input=info.encode())
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: B/u.lean:", done.stderr)
        self.assertNotIn("read from the index", done.stderr)

    def test_missing_blob_fails_without_fetch(self) -> None:
        self.commit({"A/a.lean": META})
        blob = self.git("hash-object", "-w", "--stdin", input=b"-- lost\n")
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},B/lost.lean")
        self.git("update-index", "--skip-worktree", "--", "B/lost.lean")
        (self.repo / ".git" / "objects" / blob[:2] / blob[2:]).unlink()
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: B/lost.lean: skip-worktree file absent from the working tree; "
                      "its index entry could not be read as UTF-8 text\n", done.stderr)
        self.assertIn("note [copyright]: 2 file(s) listed (1 could not be read from the index).", done.stderr)
        self.assertNotIn("(skip-worktree, read from the index)", done.stderr)

    def test_unreadable_index_fails_cleanly(self) -> None:
        self.commit({"A/a.lean": META})
        (self.repo / ".git" / "index").write_bytes(b"not an index\n")
        done = self.check("--all")
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("FAIL [copyright]: git ls-files failed", done.stderr)
        self.assertNotIn("Traceback", done.stderr)

    def test_file_and_base_modes_are_unchanged(self) -> None:
        """The cases scripts/test_scripts.sh checks, outside --all."""
        self.commit({"Meta.lean": META, "Doc.lean": "/-! module doc -/\n" + BODY})
        self.write("Apache.lean", APACHE + "\n" + BODY)
        self.write("None.lean", BODY)
        self.write("Altered.lean", CC.META.replace("All rights reserved.\n", "") + "\n" + BODY)
        self.assertEqual(self.check("Meta.lean", "Apache.lean").returncode, 0)
        for name, why in (("None.lean", "missing copyright header"), ("Doc.lean", "missing copyright header"),
                          ("Altered.lean", "differs from the standard text")):
            done = self.check(name)
            self.assertEqual(done.returncode, 1, name)
            self.assertIn(why, done.stderr, name)
        self.assertEqual(self.check("--fix", "None.lean").returncode, 0)
        self.assertEqual(self.check("None.lean").returncode, 0)
        self.assertTrue((self.repo / "None.lean").read_text().endswith(BODY))
        self.write("New.lean", "def y : Nat := 2\n")
        self.git("add", "New.lean")
        self.git("commit", "-q", "-m", "new")
        done = self.check("--base", "HEAD~1")
        self.assertEqual(done.returncode, 1)
        self.assertIn("New.lean", done.stderr)
        self.assertNotIn("Doc.lean", done.stderr)

    def make_decoy(self) -> Path:
        """A file outside the repository, which the check must never read or write."""
        decoy = self.tmp / "decoy"
        decoy.mkdir()
        (decoy / "x.lean").write_text(BODY)
        return decoy

    def test_leaf_symlink_is_rejected_and_not_written(self) -> None:
        self.commit({"A/a.lean": META, "A/x.lean": META})
        decoy = self.make_decoy()
        (self.repo / "A" / "x.lean").unlink()
        (self.repo / "A" / "x.lean").symlink_to(decoy / "x.lean")
        done = self.check("--all", "--fix")
        self.assertEqual(done.returncode, 1)
        self.assertIn("A/x.lean: is reached through a symlink or a non-directory in the working tree",
                      done.stderr)
        self.assertEqual((decoy / "x.lean").read_text(), BODY)

    def test_parent_symlink_is_rejected_and_not_written(self) -> None:
        self.commit({"M.lean": META, "A/x.lean": META})
        decoy = self.make_decoy()
        shutil.rmtree(self.repo / "A")
        (self.repo / "A").symlink_to(decoy)
        done = self.check("--all", "--fix")
        self.assertEqual(done.returncode, 1)
        self.assertIn("A/x.lean: is reached through a symlink or a non-directory in the working tree",
                      done.stderr)
        self.assertEqual((decoy / "x.lean").read_text(), BODY)
        self.assertEqual(sorted(p.name for p in decoy.iterdir()), ["x.lean"])

    def test_non_regular_visible_paths_fail(self) -> None:
        self.commit({"A/a.lean": META, "A/d.lean": META, "A/f.lean": META})
        (self.repo / "A" / "d.lean").unlink()
        (self.repo / "A" / "d.lean").mkdir()
        (self.repo / "A" / "f.lean").unlink()
        os.mkfifo(self.repo / "A" / "f.lean")
        done = self.check("--all", "--fix")
        self.assertEqual(done.returncode, 1)
        self.assertIn("A/d.lean: is not a regular file in the working tree", done.stderr)
        self.assertIn("A/f.lean: is not a regular file in the working tree", done.stderr)

    @unittest.skipIf(hasattr(os, "geteuid") and os.geteuid() == 0, "root reads any directory")
    def test_unreadable_parent_is_not_treated_as_absent(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META})
        self.hide("B/b.lean")
        (self.repo / "B").chmod(0)
        self.addCleanup((self.repo / "B").chmod, 0o755)
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("FAIL [copyright]: B/b.lean: cannot be read (PermissionError)", done.stderr)
        self.assertNotIn("read from the index", done.stderr)

    def test_crlf_file_gets_the_same_verdict_visible_and_hidden(self) -> None:
        crlf = META.replace("\n", "\r\n")
        self.commit({"A/v.lean": crlf, "B/h.lean": crlf})
        self.hide("B/h.lean")
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            self.assert_refused(done, ["B/h.lean"], 2, before)
            self.assertEqual((self.repo / "A" / "v.lean").read_bytes(), crlf.encode())
            strict = subprocess.run(STRICT_GIT + ["cat-file", "blob", ":B/h.lean"], cwd=self.repo, env=self.env,
                                    capture_output=True, timeout=60)
            self.assertNotEqual(strict.returncode, 0)
            self.assertEqual(strict.stdout, b"")
            return
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout,
                         "ok [copyright]: 2 file(s) checked (1 skip-worktree file(s) read from the index).\n")
        self.assertEqual((self.repo / "A" / "v.lean").read_bytes(), crlf.encode())
        blob = subprocess.run(STRICT_GIT + ["cat-file", "blob", ":B/h.lean"], cwd=self.repo, env=self.env,
                              capture_output=True, timeout=60).stdout
        self.assertEqual(blob, crlf.encode())

    def test_counts_say_which_index_reads_failed(self) -> None:
        self.commit({"B/b.lean": META})
        blob = self.git("hash-object", "-w", "--stdin", input=b"-- lost\n")
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},B/lost.lean")
        self.hide("B/b.lean")
        self.git("update-index", "--skip-worktree", "--", "B/lost.lean")
        (self.repo / ".git" / "objects" / blob[:2] / blob[2:]).unlink()
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean", "B/lost.lean"], 2, before)
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/lost.lean: skip-worktree file absent from the working tree; "
                      "its index entry could not be read as UTF-8 text\n", done.stderr)
        self.assertIn("note [copyright]: 2 file(s) listed (1 skip-worktree file(s) read from the index, "
                      "1 could not be read from the index).", done.stderr)
        self.assertNotIn("B/b.lean", done.stderr)

    def fake_run(self, stdout: bytes, returncode: int = 0):
        """Stand in for subprocess.run inside the script, returning fixed output."""
        def run(*args, **kwargs):
            return subprocess.CompletedProcess(args, returncode, stdout, b"")
        return mock.patch.object(CC.subprocess, "run", run)

    def test_ls_files_parser_keeps_odd_paths(self) -> None:
        oid = "a" * 40
        raw = (f"H 100644 {oid} 0\tA/new\nline.lean\0".encode()
               + f"S 100644 {oid} 0\tA/tab\tname.lean\0".encode()
               + f"H 100644 {oid} 0\t".encode() + b"A/\xff.lean\0")
        with self.fake_run(raw):
            entries = CC.tracked_entries()
        self.assertEqual(list(entries), ["A/new\nline.lean", "A/tab\tname.lean", os.fsdecode(b"A/\xff.lean")])
        self.assertEqual(os.fsencode(list(entries)[2]), b"A/\xff.lean")
        self.assertEqual(entries["A/tab\tname.lean"], [["S", "100644", oid, "0"]])

    def test_ls_files_parser_rejects_malformed_records(self) -> None:
        oid = "a" * 40
        for raw in (b"H 100644 \xff 0\tA/a.lean\0", f"H 100644 {oid}\tA/a.lean\0".encode(),
                    f"H 100644 {oid} 0 A/a.lean\0".encode()):
            with self.fake_run(raw), self.assertRaises(SystemExit):
                CC.tracked_entries()

    def test_cat_file_parser_frames_strictly(self) -> None:
        a, b = "a" * 40, "b" * 40
        with self.fake_run(f"{a} blob 3\nabc\n{b} missing\n".encode()):
            self.assertEqual(CC.read_blobs([a, b]), {a: b"abc", b: None})
        with self.fake_run(f"{a} tree 2\nxy\n".encode()):
            self.assertEqual(CC.read_blobs([a]), {a: None})
        bad = (f"{a} blob 5\nabc\n",                 # truncated content
               f"{a} blob 3\nabc\nextra",            # bytes after the last frame
               f"{b} blob 3\nabc\n",                 # header for another object
               f"{a} ambiguous\n",                   # unexpected record
               f"{a} blob 3\nabc")                   # no terminating newline
        for out in bad:
            with self.fake_run(out.encode()), self.assertRaises(SystemExit, msg=out):
                CC.read_blobs([a])

    def test_failed_cat_file_reads_nothing(self) -> None:
        a = "a" * 40
        with self.fake_run(b"", returncode=129):
            self.assertEqual(CC.read_blobs([a]), {a: None})

    def test_fix_refuses_a_hard_linked_file(self) -> None:
        self.commit({"A/a.lean": META, "A/x.lean": BODY})
        decoy = self.make_decoy()
        (self.repo / "A" / "x.lean").unlink()
        os.link(decoy / "x.lean", self.repo / "A" / "x.lean")
        done = self.check("--all", "--fix")
        self.assertEqual(done.returncode, 1)
        self.assertIn("A/x.lean: missing copyright header; not fixed: has other hard links", done.stderr)
        self.assertEqual((decoy / "x.lean").read_text(), BODY)

    def test_git_reads_are_local_only(self) -> None:
        for known, prefix in ((True, ["git", "--no-lazy-fetch", "--no-replace-objects"]),
                              (False, ["git", "--no-replace-objects"])):
            calls = []

            def run(argv, **kwargs):
                calls.append(argv)
                if argv[-1] == "version":
                    return subprocess.CompletedProcess(argv, 0 if known else 129, b"", b"")
                out = b"" if "ls-files" in argv else ("a" * 40 + " missing\n").encode()
                return subprocess.CompletedProcess(argv, 0, out, b"")
            with mock.patch.object(CC.subprocess, "run", run), mock.patch.object(CC, "_reader", []):
                CC.tracked_entries()
                CC.read_blobs(["a" * 40])
            self.assertEqual(calls[0], ["git", "--no-lazy-fetch", "version"])
            self.assertEqual(len(calls), 3)
            for argv in calls[1:]:
                listing = "ls-files" in argv
                options = argv[:argv.index("ls-files" if listing else "cat-file")]
                expected = prefix if listing else ["git", "--no-lazy-fetch", "--no-replace-objects"]
                self.assertEqual(options[:len(expected)], expected, (known, listing))
                for setting in ("core.fsmonitor=false", "core.hooksPath=/dev/null", "protocol.allow=never"):
                    self.assertIn(setting, options)

    def test_git_reads_allow_no_transport_whatever_is_inherited(self) -> None:
        calls = []

        def run(argv, **kwargs):
            calls.append((argv, kwargs.get("env")))
            out = b"" if "ls-files" in argv else ("a" * 40 + " missing\n").encode()
            return subprocess.CompletedProcess(argv, 0, out, b"")
        inherited = {"GIT_ALLOW_PROTOCOL": "http:file", "GIT_NO_LAZY_FETCH": "0",
                     "GIT_CONFIG_PARAMETERS": "'protocol.file.allow'='always'"}
        with mock.patch.dict(os.environ, inherited), mock.patch.object(CC.subprocess, "run", run), \
                mock.patch.object(CC, "_reader", []):
            CC.tracked_entries()
            CC.read_blobs(["a" * 40])
            self.assertEqual(os.environ["GIT_ALLOW_PROTOCOL"], "http:file")
            self.assertEqual(os.environ["GIT_NO_LAZY_FETCH"], "0")
        self.assertEqual(calls[0][0], ["git", "--no-lazy-fetch", "version"])
        self.assertEqual(len(calls), 3)
        for argv, env in calls:
            self.assertIsNotNone(env, argv)
            self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "", argv)
            self.assertEqual(env["GIT_NO_LAZY_FETCH"], "1", argv)
        for argv, _ in calls[1:]:
            self.assertIn("protocol.allow=never", argv)

    def test_inherited_protocol_settings_do_not_change_a_check(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META})
        self.hide("B/b.lean")
        self.git("config", "protocol.file.allow", "always")
        self.env["GIT_ALLOW_PROTOCOL"] = "file:http"
        before = self.index_digest()
        done = self.check("--all")
        if not GIT_HAS_NO_LAZY_FETCH:
            return self.assert_refused(done, ["B/b.lean"], 2, before)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout,
                         "ok [copyright]: 2 file(s) checked (1 skip-worktree file(s) read from the index).\n")

    def use_git_without_no_lazy_fetch(self) -> Path:
        """Put a git on PATH that rejects --no-lazy-fetch, as Git did before it had the option."""
        log = self.tmp / "old-git.log"
        (self.bin / "git").unlink()
        wrapper = self.bin / "git"
        wrapper.write_text(
            "#!/bin/sh\n"
            f"printf '%s\\n' \"$*\" >> {log}\n"
            'for arg in "$@"; do\n'
            '  if [ "$arg" = --no-lazy-fetch ]; then echo "unknown option: --no-lazy-fetch" >&2; exit 129; fi\n'
            "done\n"
            f'exec {GIT_BIN} "$@"\n')
        wrapper.chmod(0o755)
        return log

    def test_git_without_no_lazy_fetch_checks_an_ordinary_checkout(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": APACHE + "\n" + BODY})
        log = self.use_git_without_no_lazy_fetch()
        done = self.check("--all")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, "ok [copyright]: 2 file(s) checked.\n")
        listing = [line for line in log.read_text().splitlines() if "ls-files" in line]
        self.assertEqual(len(listing), 1)
        self.assertIn("protocol.allow=never", listing[0])
        self.assertIn("--no-replace-objects", listing[0])
        self.assertNotIn("cat-file", log.read_text())

    def test_git_without_no_lazy_fetch_builds_fixtures_and_checks(self) -> None:
        """The fixtures themselves, not only the check, run on a Git without the option."""
        log = self.use_git_without_no_lazy_fetch()
        self.commit({"A/a.lean": META, "B/b.lean": APACHE + "\n" + BODY})
        self.git("update-index", "--skip-worktree", "--", "B/b.lean")
        self.git("update-index", "--no-skip-worktree", "--", "B/b.lean")
        done = self.check("--all")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, "ok [copyright]: 2 file(s) checked.\n")
        calls = log.read_text().splitlines()
        fixture = [line for line in calls if line.split(" ")[0] != "--no-lazy-fetch"]
        self.assertTrue(any(" commit " in f" {line} " for line in fixture))
        for line in fixture:
            self.assertIn("protocol.allow=never", line)
            self.assertIn("--no-replace-objects", line)

    def test_git_without_no_lazy_fetch_fails_left_out_files(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META})
        self.hide("B/b.lean")
        self.use_git_without_no_lazy_fetch()
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/b.lean: skip-worktree file absent from the working tree; "
                      "its index entry could not be read as UTF-8 text\n", done.stderr)
        self.assertIn("note [copyright]: 2 file(s) listed (1 could not be read from the index).", done.stderr)

    def test_git_without_no_lazy_fetch_still_fails_a_missing_object(self) -> None:
        self.commit({"A/a.lean": META})
        blob = self.git("hash-object", "-w", "--stdin", input=b"-- lost\n")
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},B/lost.lean")
        self.git("update-index", "--skip-worktree", "--", "B/lost.lean")
        (self.repo / ".git" / "objects" / blob[:2] / blob[2:]).unlink()
        self.use_git_without_no_lazy_fetch()
        done = self.check("--all")
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/lost.lean: skip-worktree file absent from the working tree; "
                      "its index entry could not be read as UTF-8 text\n", done.stderr)

    def test_sparse_index_is_read_without_materializing(self) -> None:
        self.commit({"A/a.lean": META, "B/b.lean": META, "B/c.lean": BODY})
        self.git("sparse-checkout", "init", "--cone", "--sparse-index")
        self.git("sparse-checkout", "set", "A")
        self.assertFalse((self.repo / "B").exists())
        before = self.index_digest()
        done = self.check("--all", "--fix")
        if not GIT_HAS_NO_LAZY_FETCH:
            self.assert_refused(done, ["B/b.lean", "B/c.lean"], 3, before)
            self.assertFalse((self.repo / "B").exists())
            return
        self.assertEqual(done.returncode, 1)
        self.assertIn("B/c.lean: missing copyright header (skip-worktree, read from the index)", done.stderr)
        self.assertIn("note [copyright]: 3 file(s) listed (2 skip-worktree file(s) read from the index).",
                      done.stderr)
        self.assertFalse((self.repo / "B").exists())
        self.assertEqual(self.index_digest(), before)

    def test_index_problem_rejects_unsafe_entries(self) -> None:
        oid = "a" * 40
        good = [["S", "100644", oid, "0"]]
        self.assertIsNone(CC.index_problem("B/b.lean", good))
        self.assertIsNone(CC.index_problem("B/b.lean", [["S", "100755", "b" * 64, "0"]]))
        self.assertEqual(CC.index_problem("B/b.lean", [["H", "100644", oid, "0"]]),
                         "tracked file is missing from the working tree")
        for path in ("../b.lean", "/abs/b.lean", "B/../../b.lean", "B\\b.lean"):
            self.assertEqual(CC.index_problem(path, good), "skip-worktree entry has an unsafe path", path)
        self.assertEqual(CC.index_problem("B/b.lean", [["S", "100644", "xyz", "0"]]),
                         "skip-worktree entry has a malformed object id")
        self.assertEqual(CC.index_problem("B/b.lean", [["S", "100644", oid, "2"]]),
                         "skip-worktree entry is unmerged")


if __name__ == "__main__":
    unittest.main()
