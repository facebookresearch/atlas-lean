# Compiling a one-counter resolver into a deterministic automaton

Trace the effective conversion used for a history-deterministic one-counter
VASS with coverability acceptance. The proof obligations are to construct the
language-equivalent deterministic one-counter automaton with zero tests and
to account for the doubly exponential size bound used in the regularity test.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [One-counter automata and zero tests](../../extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5, proof of Theorem 11, p. 18:10, and §5.3, discussion of Theorem 19, p. 18:14, citing Prakash and Thejaswini [32].
