# Verified software

Results of software verification: Lean proofs about specific programs, such as
their memory safety, functional correctness, termination or cost, together with
the models of those programs that the proofs are about. This folder holds
results only; reusable mathematics and computer science go into
[`library/`](../library/), and the tools that produce verification results are
not kept here.

Each verified program gets its own folder, whose README:

- names the program and the exact version verified, with a pinned source;
- states what is proved, and under which assumptions;
- says where the model the proofs are about may differ from the program itself.

No Lake library builds Lean files placed here yet, and the repository's checks
refuse them: Lean here needs a library declared in `lakefile.toml` and in the
checks that list the libraries.

There are no programs here yet. The CPython listsort development is in
[`library/CSLibExt/Algorithms/Lean/Sort/CPythonListsort/`](../library/CSLibExt/Algorithms/Lean/Sort/CPythonListsort/)
for now: moving it here would change its module names.
