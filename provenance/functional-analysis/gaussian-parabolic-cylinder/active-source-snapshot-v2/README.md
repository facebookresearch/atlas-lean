# Eight original Gaussian and parabolic-cylinder sources

The committed chunk contains eight original MathlibExt source files. Each JSONL
row preserves the exact UTF-8 `source_text`, author notices, byte and line counts
and SHA256. The manifest records the file's position in this chunk and its hashes.
Current exports may differ through the adaptations recorded in the export ledgers.
The original source bytes in this archive remain unchanged.

Verify the original rows and their manifest bindings:

```sh
python3 ../../residual-analysis/active-source-snapshot-v2/verify_snapshot.py ../source/source-snapshot/manifest.txt
```

Restore the verified original files into a fresh directory:

```sh
python3 ../../residual-analysis/active-source-snapshot-v2/verify_snapshot.py ../source/source-snapshot/manifest.txt --output restored-source
```

The verifier uses the Python standard library. It rejects unsafe paths, duplicate
or missing rows, changed bytes and inconsistent chunk positions.
