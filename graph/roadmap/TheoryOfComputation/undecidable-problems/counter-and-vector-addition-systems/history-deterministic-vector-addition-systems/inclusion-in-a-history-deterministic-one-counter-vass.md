# Inclusion in a history-deterministic one-counter VASS is decidable

Use coverability acceptance. Given an $\varepsilon$-free history-deterministic
one-counter VASS $A$ and an $\varepsilon$-free nondeterministic VASS $B$ over
the same alphabet, it is decidable whether $L(B)\subseteq L(A)$. The number
of counters of $B$ is unrestricted.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Converting a succinct one-counter net to unary updates](succinct-to-unary-conversion-for-one-counter-nets.md)
- [Compiling a one-counter resolver into a deterministic automaton](one-counter-resolver-compilation.md)
- [The one-zero-test product for the inclusion algorithm](one-zero-test-product-for-inclusion.md)

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §2, p. 18:4 (language classes), and §5, Theorem 11 and its proof, p. 18:10.
- Keya Prakash and K. S. Thejaswini, [“On History-Deterministic One-Counter Nets”](https://doi.org/10.1007/978-3-031-30829-1_11), FoSSaCS 2023, §5.1, p. 233 (converting the right-hand net from binary-encoded integer updates to unary updates before compilation).
