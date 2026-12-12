# History-deterministic definability under reachability is undecidable

Given an $\varepsilon$-free nondeterministic VASS $A$ with reachability
acceptance, it is undecidable whether some $\varepsilon$-free
history-deterministic VASS recognizes $L(A)$ under reachability acceptance.
The prospective recognizer may have any finite number of counters; acceptance
requires a final state with all counters zero.

## Proof idea

The reduction combines the input of the reachability universality problem
with the bounded-tail language on two padded tracks. A universal input gives
a regular language; a missing word on the first track leaves the obstruction
to history-determinism on the second.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The universality input for the reachability reduction](universality-input-for-the-reachability-reduction.md)
- [A bounded tail separates nondeterministic and history-deterministic reachability languages](bounded-tail-separates-reachability-languages.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §2, p. 18:4 (the class $H^0$), and §5.2, Theorem 18 and its proof, p. 18:14.
