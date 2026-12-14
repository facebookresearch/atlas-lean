#!/usr/bin/env python3
"""Tests for the temporary shims at the root of scripts/ (scripts/README.md, "Temporary shims").

    python3 -m unittest discover -s scripts -p test_shims.py -v

Every shim the README lists is exactly the shim of its moved script, and that script exists; the README lists every
shim. The scripts these tests run need no Autoform: the shims of the wiki's scripts, which import it, are run and
imported by the shim test of scripts/graph/test_graph_batch.py, in Blueprint Pages' wiki tests.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"
# The files at the root of scripts/ that are no shims.
NOT_SHIMS = {"check.sh", "test_scripts.sh", "worker", "check_copyright.py", "check_lake_surface.py", "ci_scope.py",
             "test_ci_scope.py", "test_shims.py", "__init__.py"}
PYTHON = '''#!/usr/bin/env python3
"""Temporary shim: this script moved to scripts/{folder}/{name}.py.

Run as a script, it runs the moved script with the same arguments and, as a direct run has it, the moved script's
folder first on sys.path and this one off it. Imported, with only scripts/ on sys.path or as part of the scripts
package, it is the moved module itself: the same module object. Use the new path: this file goes, with the other
shims, once every caller has moved (scripts/README.md, "Temporary shims").
"""
import os
import sys

_FOLDER = os.path.join(os.path.dirname(os.path.realpath(__file__)), "{folder}")
if __name__ == "__main__":
    # Nothing but sys and os is imported before this folder leaves sys.path, so that no module of scripts/ named like
    # a standard one is loaded in that one's place.
    _HERE = os.path.dirname(_FOLDER)
    sys.path[:] = [entry for entry in sys.path if os.path.realpath(entry or os.curdir) != _HERE]
    import runpy
    sys.path.insert(0, _FOLDER)
    runpy.run_path(os.path.join(_FOLDER, "{name}.py"), run_name="__main__")
elif __package__:
    import importlib
    sys.modules[__name__] = importlib.import_module(f"{{__package__}}.{folder}.{name}")
else:
    import importlib.util
    if _FOLDER not in sys.path:
        sys.path.insert(0, _FOLDER)
    _spec = importlib.util.spec_from_file_location(__name__, os.path.join(_FOLDER, "{name}.py"))
    _module = importlib.util.module_from_spec(_spec)
    sys.modules[__name__] = _module
    _spec.loader.exec_module(_module)
'''
SHELL = '''#!/usr/bin/env bash
# Temporary shim: this script moved to scripts/{folder}/{name}. Run, it runs the moved script with the same
# arguments. This file goes, with the other shims, once every caller has moved (scripts/README.md, "Temporary shims").
exec bash "$(dirname "${{BASH_SOURCE[0]}}")/{folder}/{name}" "$@"
'''
JAVASCRIPT = '''// Temporary shim: this script moved to scripts/{folder}/{name}, which the site serves as
// javascripts/pages-packing.js. Run with Node (`node scripts/{name}`) or required, it runs the moved script
// and exports what it exports. It is no copy of the loader: never serve or pack this file. It goes, with the other
// shims, once every caller has moved (scripts/README.md, "Temporary shims").
module.exports = require("./{folder}/{name}");
'''
# Moved scripts that import nothing of Autoform, which these tests run through their shims, with arguments and
# whether those arguments succeed: merged_list.py, which takes two revisions and no options, refuses them.
RUN_HERE = (("graph/card_moves.py", ["--help"], True), ("graph/next_task.py", ["--help"], True),
            ("landing/merged_list.py", ["--help"], False), ("landing/remerge_bookkeeping.py", ["--help"], True),
            ("checks/check_public_references.py", ["--help"], True))


def listed() -> dict[str, str]:
    """The README's table of shims: the old path's file name, and the folder it moved to."""
    text = (SCRIPTS / "README.md").read_text(encoding="utf-8")
    table = text.split("### Temporary shims", 1)[1].split("\n## ", 1)[0]
    rows = re.findall(r"^\| `scripts/([^`/]+)` \| `scripts/([a-z]+)/\1` \|$", table, re.M)
    return dict(rows)


def run(*argv: str, errors: bool = False) -> tuple:
    env = {key: value for key, value in os.environ.items() if not key.startswith(("GIT_", "PYTHON"))}
    result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, env=env)
    return (result.returncode, result.stdout, result.stderr) if errors else (result.returncode, result.stdout)


class ShimTests(unittest.TestCase):
    def test_the_readme_lists_every_shim(self):
        shims = listed()
        self.assertTrue(shims)
        files = {path.name for path in SCRIPTS.iterdir() if path.is_file()} - NOT_SHIMS
        files = {name for name in files if not name.endswith((".json", ".jsonl", ".txt", ".md"))}
        self.assertEqual(files, set(shims))

    def test_each_shim_is_exactly_its_moved_scripts(self):
        for name, folder in listed().items():
            with self.subTest(shim=name):
                self.assertTrue((SCRIPTS / folder / name).is_file(), f"scripts/{folder}/{name} is missing")
                stem, suffix = os.path.splitext(name)
                template = {".py": PYTHON, ".sh": SHELL, ".js": JAVASCRIPT}[suffix]
                expected = template.format(folder=folder, name=stem if suffix == ".py" else name)
                self.assertEqual((SCRIPTS / name).read_text(encoding="utf-8"), expected)
                if suffix in (".py", ".sh"):
                    self.assertTrue(os.access(SCRIPTS / name, os.X_OK), f"scripts/{name} is not executable")

    def test_a_shim_runs_its_moved_script_with_the_same_arguments(self):
        for moved, arguments, succeeds in RUN_HERE:
            shim = "scripts/" + moved.split("/", 1)[1]
            with self.subTest(shim=shim):
                direct = run(sys.executable, "scripts/" + moved, *arguments, errors=True)
                self.assertEqual(direct[0] == 0, succeeds, direct[2])
                self.assertTrue(direct[1] or direct[2])
                self.assertEqual(run(sys.executable, shim, *arguments, errors=True), direct)
        self.assertEqual(run("bash", "scripts/check_health.sh", "--no-such-option")[0],
                         run("bash", "scripts/checks/check_health.sh", "--no-such-option")[0])

    def test_a_run_through_a_shim_loads_nothing_of_scripts_in_a_standard_modules_place(self):
        # remerge_bookkeeping.py's guard relies on it: run as `python3 scripts/<name>.py`, a shim imports only sys and
        # os before it takes scripts/ off sys.path, so a module of scripts/ named like a standard one (fnmatch, re,
        # runpy, importlib, pathlib) is never loaded, and the moved script sees the sys.path a direct run gives it.
        with tempfile.TemporaryDirectory() as temp:
            scripts = Path(temp).resolve() / "scripts"
            (scripts / "landing").mkdir(parents=True)
            (scripts / "probe.py").write_text(PYTHON.format(folder="landing", name="probe"))
            (scripts / "landing" / "probe.py").write_text(
                "import fnmatch, re, sys\n"
                "print(fnmatch.__file__); print(re.__file__)\n"
                f"print({str(scripts)!r} in [__import__('os').path.realpath(p or '.') for p in sys.path])\n"
                "print(sys.path[0])\n")
            for name in ("fnmatch", "re", "runpy", "importlib", "pathlib", "os", "sys"):
                (scripts / f"{name}.py").write_text("raise SystemExit('SHADOWED')\n")
            result = subprocess.run([sys.executable, str(scripts / "probe.py")], capture_output=True, text=True,
                                    cwd=temp, env={key: value for key, value in os.environ.items()
                                                   if not key.startswith("PYTHON")})
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            lines = result.stdout.splitlines()
            self.assertNotIn("SHADOWED", result.stdout + result.stderr)
            self.assertFalse(lines[0].startswith(str(scripts)), lines[0])
            self.assertFalse(lines[1].startswith(str(scripts)), lines[1])
            self.assertEqual(lines[2:], ["False", str(scripts / "landing")])

    def test_an_imported_shim_is_the_moved_module_itself(self):
        code = ("import sys; sys.path.insert(0, 'scripts'); import card_moves, next_task; "
                "assert sys.modules['card_moves'] is card_moves; "
                "print(card_moves.__file__); print(card_moves.ROOT); print(next_task.__file__)")
        self.assertEqual(run(sys.executable, "-I", "-c", code), (0, "\n".join([
            str(SCRIPTS / "graph" / "card_moves.py"), str(ROOT), str(SCRIPTS / "graph" / "next_task.py")]) + "\n"))
        code = ("import scripts.card_moves as shim, scripts.graph.card_moves as moved; assert shim is moved; "
                "print(shim.ROOT)")
        self.assertEqual(run(sys.executable, "-c", code), (0, f"{ROOT}\n"))


if __name__ == "__main__":
    unittest.main()
