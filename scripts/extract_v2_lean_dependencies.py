#!/usr/bin/env python3
"""Temporary shim: this script moved to scripts/graph/extract_v2_lean_dependencies.py.

Run as a script, it runs the moved script with the same arguments and, as a direct run has it, the moved script's
folder first on sys.path and this one off it. Imported, with only scripts/ on sys.path or as part of the scripts
package, it is the moved module itself: the same module object. Use the new path: this file goes, with the other
shims, once every caller has moved (scripts/README.md, "Temporary shims").
"""
import os
import sys

_FOLDER = os.path.join(os.path.dirname(os.path.realpath(__file__)), "graph")
if __name__ == "__main__":
    # Nothing but sys and os is imported before this folder leaves sys.path, so that no module of scripts/ named like
    # a standard one is loaded in that one's place.
    _HERE = os.path.dirname(_FOLDER)
    sys.path[:] = [entry for entry in sys.path if os.path.realpath(entry or os.curdir) != _HERE]
    import runpy
    sys.path.insert(0, _FOLDER)
    runpy.run_path(os.path.join(_FOLDER, "extract_v2_lean_dependencies.py"), run_name="__main__")
elif __package__:
    import importlib
    sys.modules[__name__] = importlib.import_module(f"{__package__}.graph.extract_v2_lean_dependencies")
else:
    import importlib.util
    if _FOLDER not in sys.path:
        sys.path.insert(0, _FOLDER)
    _spec = importlib.util.spec_from_file_location(__name__, os.path.join(_FOLDER, "extract_v2_lean_dependencies.py"))
    _module = importlib.util.module_from_spec(_spec)
    sys.modules[__name__] = _module
    _spec.loader.exec_module(_module)
