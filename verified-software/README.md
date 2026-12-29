# Verified software

This folder records what Lean proofs establish about specific programs, such as their memory
safety, functional correctness, termination or cost. The proofs, and the models of the
programs they are about, can't go here yet: the checks refuse Lean files, since no library
builds them.

Each program gets its own folder, whose README:

- names the program and the exact version verified, with a pinned source;
- states what is proved, and under which assumptions;
- says where the model the proofs are about may differ from the program itself.

To build Lean files here, declare a library in `lakefile.toml` and in the checks that list
the libraries. For now, the CPython listsort proofs stay in
[`CSLibExt`](../library/CSLibExt/Algorithms/Lean/Sort/CPythonListsort/): moving them
would change their module names.

Reusable mathematics and computer science go in [`library/`](../library/). Tools that produce
verification results aren't kept here.
