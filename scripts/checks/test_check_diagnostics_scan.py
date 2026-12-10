#!/usr/bin/env python3
"""How scripts/checks/check_diagnostics.sh reads the scan of its build log.

The script records `lake build` output with `tee` and scans the log with `grep`, which
exits 0 on a match, 1 on no match and above 1 when it cannot read the log. Only a scan
that read the log and found nothing may print `ok [diagnostics]`; a scan that failed is
a diagnostics failure.

Each test copies check_diagnostics.sh into a throwaway repository and runs it with a fake
`lake`, a `tee` wrapper around the real `tee`, and the real `grep`, in an environment built
from scratch (no inherited variables; HOME and TMPDIR inside the throwaway directory). No
Lean, Git or network.

Run with: python3 -m unittest discover -s scripts/checks -p test_check_diagnostics_scan.py
"""

from __future__ import annotations

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "check_diagnostics.sh"
TIMEOUT = 30
CLEAN = "Build completed successfully."
SORRY = "warning: MathlibExt/Bad.lean:1:1: declaration uses 'sorry'"
NATIVE = "warning: Using `native_decide` is not allowed in mathlib"
OK = "ok [diagnostics]"

GUARD = '[[ "$PWD" == "$FAKE_SANDBOX" ]] || { echo "fake ran outside its sandbox: $PWD" >&2; exit 99; }\n'
FAKE_LAKE = ("#!/bin/bash\n" + GUARD + 'echo lake >>"$FAKE_LAKE_LOG"\n'
             'printf \'%s\\n\' "$FAKE_LAKE_OUTPUT"\nexit "${FAKE_LAKE_STATUS:-0}"\n')
# The real tee, unchanged. TEE_MODE=remove then deletes this run's own log (the script's
# mktemp file in the throwaway TMPDIR) before the scan; TEE_MODE=fail exits 1.
FAKE_TEE = ("#!/bin/bash\n" + GUARD + '/usr/bin/tee "$@"\ns=$?\n'
            'case "${TEE_MODE:-}" in\n'
            '  remove)\n'
            '    case "$1" in "$TMPDIR"/atlas-build.*) ;; *) echo "tee: refusing $1" >&2; exit 98 ;; esac\n'
            '    [[ -f "$1" && ! -L "$1" ]] || { echo "tee: not a regular file: $1" >&2; exit 98; }\n'
            '    /bin/rm -f -- "$1" ;;\n'
            '  fail) exit 1 ;;\n'
            'esac\nexit "$s"\n')


class CheckDiagnosticsScanTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp(prefix="atlas-diagnostics-scan-")).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        self.repo = self.root / "repo"
        self.bin = self.root / "bin"
        self.home = self.root / "home"
        self.tmp = self.root / "tmp"
        for path in (self.repo / "scripts" / "checks", self.bin, self.home, self.tmp):
            path.mkdir(parents=True)
        shutil.copy2(SCRIPT, self.repo / "scripts" / "checks" / "check_diagnostics.sh")
        for name, text in (("lake", FAKE_LAKE), ("tee", FAKE_TEE)):
            (self.bin / name).write_text(text)
            (self.bin / name).chmod(0o755)
        self.lake_log = self.root / "lake.log"

    def run_check(self, output: str, *, lake_status: int = 0, tee_mode: str = "") -> subprocess.CompletedProcess[str]:
        env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "HOME": str(self.home),
            "TMPDIR": str(self.tmp),
            "LC_ALL": "C",
            "FAKE_SANDBOX": str(self.repo),
            "FAKE_LAKE_LOG": str(self.lake_log),
            "FAKE_LAKE_OUTPUT": output,
            "FAKE_LAKE_STATUS": str(lake_status),
            "TEE_MODE": tee_mode,
        }
        self.assertFalse([k for k in env if any(t in k.upper() for t in ("TOKEN", "SECRET", "PASSWORD", "GITHUB", "GH_"))],
                         "the environment is built from scratch and carries no credentials")
        self.assertEqual(shutil.which("lake", path=env["PATH"]), str(self.bin / "lake"))
        self.assertEqual(shutil.which("tee", path=env["PATH"]), str(self.bin / "tee"))
        self.assertIsNone(shutil.which("grep", path=str(self.bin)), "grep must be the real one")
        result = subprocess.run([str(self.repo / "scripts" / "checks" / "check_diagnostics.sh")], cwd=self.repo, env=env,
                                stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=TIMEOUT, check=False)
        self.assertEqual(self.lake_log.read_text().splitlines(), ["lake"], "Lake must run exactly once")
        self.assertEqual(sorted(p.name for p in self.tmp.iterdir()), [], "the build log must not be left behind")
        return result

    def test_clean_log_passes(self) -> None:
        result = self.run_check(CLEAN)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(CLEAN, result.stdout, "live build output must stay visible")
        self.assertIn(OK, result.stdout)
        self.assertEqual(result.stderr, "")

    def test_forbidden_diagnostics_are_rejected(self) -> None:
        for line in (SORRY, NATIVE):
            with self.subTest(line=line):
                self.lake_log.unlink(missing_ok=True)
                result = self.run_check(f"{CLEAN}\n{line}")
                self.assertEqual(result.returncode, 1)
                self.assertIn("FAIL [diagnostics]: forbidden compiler diagnostic:", result.stderr)
                self.assertIn(line, result.stderr)
                self.assertNotIn(OK, result.stdout)

    def test_unreadable_log_is_a_failure_not_a_clean_scan(self) -> None:
        for output in (CLEAN, f"{CLEAN}\n{SORRY}"):
            with self.subTest(output=output):
                self.lake_log.unlink(missing_ok=True)
                result = self.run_check(output, tee_mode="remove")
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn(OK, result.stdout)
                self.assertIn("FAIL [diagnostics]: could not scan the build output", result.stderr)
                self.assertIn("No such file or directory", result.stderr, "the failure must come from grep")

    def test_failed_build_is_still_reported(self) -> None:
        result = self.run_check(f"error: MathlibExt/Bad.lean:1:1: unknown identifier\n{SORRY}", lake_status=17)
        self.assertEqual(result.returncode, 1)
        self.assertIn("FAIL [build]: audited libraries do not build.", result.stderr)
        self.assertNotIn(OK, result.stdout)

    def test_failed_recording_is_still_reported(self) -> None:
        result = self.run_check(CLEAN, tee_mode="fail")
        self.assertEqual(result.returncode, 1)
        self.assertIn("FAIL [build]: audited libraries do not build.", result.stderr)
        self.assertNotIn(OK, result.stdout)


if __name__ == "__main__":
    unittest.main()
