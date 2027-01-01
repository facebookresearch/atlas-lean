# Deterministic register automata

A [register automaton without guessing](register-automaton.md) over a relational structure $M$ is *deterministic* (a DRA) if it has exactly one initial state and satisfies the following condition. Whenever two rules have the same source and label and their guards hold together for some assignment of atoms to all registers and the current input in $M$, the rules have the same target and the same write: both write to the same register or neither writes. The assignment need not be reachable. There need not be an enabled rule for every input.

## Sources

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 5.
