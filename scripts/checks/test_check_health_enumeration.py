"""Exercise the health check's enumeration status in a tiny offline fixture."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
LIBRARIES = (
    "CSLibExt", "CSLibExtTest", "MathlibExt", "MathlibExtTest", "PhyslibExt", "PhyslibExtTest",
    "Domains", "DomainsTest", "WantedExt", "OpenConjectures", "OpenConjecturesTest",
)


class HealthEnumerationTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        folders = [f"library/tests/{library}" if library.endswith("Test") else f"library/{library}" for library in LIBRARIES]
        for folder in (*folders, "scripts/checks", "bin", "home", "tmp"):
            (self.root / folder).mkdir(parents=True)
        for path in ("scripts/checks/check_health.sh", "scripts/checks/check_wanted_modules.py",
                     "scripts/check_lake_surface.py", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(ROOT / path, self.root / path)
        (self.root / "bin/python3").symlink_to(sys.executable)
        find = self.root / "bin/find"
        # The symlink enumeration, eleven library folders then `-type l -print`, is the one this fakes; any other
        # listing, as the layout check's, is the real one.
        find.write_text(
            '#!/bin/bash\n'
            'if [[ "$#" = 14 && "$1" = library/CSLibExt && "${10}" = library/OpenConjectures && \n'
            '      "${11}" = library/tests/OpenConjecturesTest && "${12}" = -type && "${13}" = l && "${14}" = -print ]]; then\n'
            '  if [[ "$FIND_OUTPUT" != "" ]]; then printf "%s\\n" "$FIND_OUTPUT"; fi\n'
            '  exit "$FIND_STATUS"\n'
            'fi\n'
            '[[ "$1" != library/CSLibExt ]] || exit 97\n'
            f'exec {shutil.which("find", path="/usr/bin:/bin")} "$@"\n', encoding="utf-8",
        )
        find.chmod(0o700)

    def check(self, status, output=""):
        return subprocess.run(
            ["/bin/bash", "scripts/checks/check_health.sh"], cwd=self.root, timeout=10,
            env={"PATH": f"{self.root}/bin:/usr/bin:/bin", "HOME": str(self.root / "home"),
                 "TMPDIR": str(self.root / "tmp"), "LC_ALL": "C", "FIND_STATUS": str(status),
                 "FIND_OUTPUT": output},
            capture_output=True, text=True,
        )

    def test_incomplete_enumeration_fails_without_success(self):
        for output in ("", "library/CSLibExt/Partial.lean"):
            with self.subTest(output=output):
                result = self.check(1, output)
                self.assertEqual(result.returncode, 1, result)
                self.assertEqual(result.stderr, "FAIL [symlinks]: could not enumerate symlinked paths "
                                                "in the audited libraries.\n")
                self.assertNotIn("ok [symlinks]", result.stdout)

    def test_successful_enumeration_preserves_controls(self):
        clean = self.check(0)
        self.assertEqual(clean.returncode, 0, clean)
        self.assertIn("ok [symlinks]", clean.stdout)
        hit = self.check(0, "library/CSLibExt/Link.lean")
        self.assertEqual(hit.returncode, 1, hit)
        self.assertIn("audited libraries must not contain symlinked paths", hit.stderr)
        self.assertIn("  library/CSLibExt/Link.lean\n", hit.stderr)
        self.assertNotIn("ok [symlinks]", hit.stdout)
