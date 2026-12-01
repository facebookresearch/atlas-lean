# Eight original Gaussian and parabolic-cylinder sources

This versioned snapshot contains only the eight original MathlibExt source files
installed by this slice. Each JSONL row preserves its exact UTF-8 `source_text`,
original author notices, byte count and SHA256. The manifest records the new
chunk position and the preceding position in the complete original archive.
Current production sources may differ through the explicitly recorded export
adaptations; this archive contains their unchanged original source versions.

Verify every original row and its manifest binding:

```sh
python3 verify_snapshot.py manifest.json
```

Restore the verified original files into a fresh directory:

```sh
python3 verify_snapshot.py manifest.json --output restored-source
```

The verifier uses only the Python standard library and rejects unsafe paths,
duplicate or missing rows, changed bytes and inconsistent chunk positions. This archive describes the eight installed source files and retains each file’s
original archive binding.
