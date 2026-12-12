# Two-counter configuration finiteness as language regularity

Fix either coverability or reachability acceptance. From a deterministic
two-counter Minsky machine $M$ one can construct an $\varepsilon$-free
history-deterministic two-counter VASS whose language is regular if and only
if the run of $M$ from its initial state with zero counters visits only
finitely many distinct configurations.

## Proof idea

The construction weakly simulates the machine, then reads a suffix of one
repeated letter. After a faithful prefix, the coverability construction bounds
the suffix length by one plus the sum of the two counter values; the
reachability variant uses that exact length instead.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Regular languages and recognition by finite automata](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §5.3, proof of Theorem 20, pp. 18:14–18:15 (coverability construction and its reachability variant).
