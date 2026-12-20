# History-determinism of a two-counter VASS is undecidable

Fix either coverability or reachability acceptance. It is undecidable whether
a given $\varepsilon$-free two-counter VASS is itself history-deterministic:
whether a resolver for this VASS can produce an accepting run on every word
of its language, choosing each transition from the run so far and the next
letter.

## Proof idea

A fresh initial state can read the same letter into either of the two systems
in the nontermination reduction. The choice must work for every continuation;
the second system's language is not contained in the first one's. The new
system is history-deterministic exactly when the first language is contained
in the second.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter nontermination as language inclusion](two-counter-nontermination-as-language-inclusion.md)
- [Undecidability of two-counter machine halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §2, p. 18:4 (resolvers), and §5.1, Theorem 16 and its proof, p. 18:12.
