# History-deterministic vector addition systems

A history-deterministic resolver chooses a transition as each letter arrives.
Whether such a resolver works for a given system is a different question from
whether *some* history-deterministic system recognizes the same language.
The latter question puts no bound on the dimension of the possible recognizer.
The undecidability reductions already use inputs without silent transitions.

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Two-counter decision problems

- [History-determinism of a two-counter VASS is undecidable](history-determinism-of-a-two-counter-vass.md)
- [Language inclusion between history-deterministic two-counter VASS is undecidable](inclusion-between-history-deterministic-two-counter-vass.md)
- [Regularity of history-deterministic two-counter VASS is undecidable](regularity-of-history-deterministic-two-counter-vass.md)

## Existence of a history-deterministic recognizer

- [History-deterministic definability under coverability is undecidable](history-deterministic-definability-under-coverability.md)
- [History-deterministic definability under reachability is undecidable](history-deterministic-definability-under-reachability.md)

## One-counter coverability algorithms

- [Inclusion in a history-deterministic one-counter VASS is decidable](inclusion-in-a-history-deterministic-one-counter-vass.md)
- [Regularity of history-deterministic one-counter VASS is in EXPSPACE](regularity-of-history-deterministic-one-counter-vass.md)

## Reductions and proof ingredients

- [Silent-response resolvers for one-counter VASS](silent-response-resolvers-for-one-counter-vass.md)
- [Eliminating silent transitions from history-deterministic one-counter VASS](eliminating-silent-transitions-from-one-counter-hd-vass.md)
- [Final-state deterministic one-counter automata](final-state-deterministic-one-counter-automata.md)
- [Two-counter nontermination as language inclusion](two-counter-nontermination-as-language-inclusion.md)
- [Undecidability of visiting infinitely many distinct two-counter configurations](infinitely-many-two-counter-configurations.md)
- [Two-counter configuration finiteness as language regularity](two-counter-configuration-finiteness-as-regularity.md)
- [Two-counter halting as coverability language definability](two-counter-halting-as-coverability-language-definability.md)
- [Union of history-deterministic coverability languages](union-of-history-deterministic-coverability-languages.md)
- [A bounded tail separates nondeterministic and history-deterministic reachability languages](bounded-tail-separates-reachability-languages.md)
- [The universality input for the reachability reduction](universality-input-for-the-reachability-reduction.md)
- [Converting a succinct one-counter net to unary updates](succinct-to-unary-conversion-for-one-counter-nets.md)
- [Compiling a one-counter resolver into a deterministic automaton](one-counter-resolver-compilation.md)
- [The one-zero-test product for the inclusion algorithm](one-zero-test-product-for-inclusion.md)
- [The regularity test on the compiled one-counter automaton](one-counter-regularity-algorithm-obligations.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §2 (semantics and resolvers), §5 (decision problems).
