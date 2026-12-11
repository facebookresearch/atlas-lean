# The one-zero-test product for the inclusion algorithm

Complement the deterministic one-counter automaton for the right-hand
language, and use its product with the left-hand VASS to test for a
counterexample to inclusion. The automaton starts with counter zero and
accepts by final control state at any counter value, not just at counter
zero. The product has one zero-testable counter; its emptiness is the
reachability test used in the reduction.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Final-state deterministic one-counter automata](final-state-deterministic-one-counter-automata.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5, proof of Theorem 11, p. 18:10, citing Valiant and Paterson [36] and Reinhardt [34].
- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §2, p. 221 (the acceptance convention for the deterministic one-counter automaton).
