# CPython listsort

This development models CPython's list sort at commit
[`67e6be7`](https://github.com/python/cpython/tree/67e6be72be9c0b75a31795ed42f9afb5eb431d47),
primarily [`Objects/listobject.c`](https://github.com/python/cpython/blob/67e6be72be9c0b75a31795ed42f9afb5eb431d47/Objects/listobject.c).
The Lean transcription, correctness proofs, and assembled results live in
`Transcription/`, `Correctness/`, and `Assembly/`, respectively.

The theorems concern the Lean model and use the hypotheses stated in each
result. They do not by themselves certify a compiled CPython binary or the
behavior of arbitrary comparison callbacks in a running interpreter.

Build with `lake build VerifiedSoftware`. The kernel regression module remains
in `CSLibExtTest` and imports the new `VerifiedSoftware.CPythonListsort` modules.
