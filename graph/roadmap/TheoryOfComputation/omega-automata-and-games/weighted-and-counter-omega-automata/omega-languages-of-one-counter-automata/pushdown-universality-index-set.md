# Universality for Büchi pushdown automata is Π¹₂-complete

Fix a finite input alphabet $X$ with at least two letters. Let $P_z$ range, by effective indices $z\in\mathbb N$, over nondeterministic Büchi pushdown automata on $X$. Write $L(P_z)$ for the words in $X^\omega$ with a complete run that visits a designated state infinitely often. Then the index set

$$
\{z\in\mathbb N : L(P_z)=X^\omega\}
$$

is $\Pi^1_2$-complete under total computable injective reductions. The input to the decision problem is a pushdown automaton presenting a context-free $\omega$-language, not a single infinite word.

**Proof sketch.** Finkel’s Remark 3.11 gives the $\Pi^1_2$ upper bound for pushdown automata. For hardness, the one-counter case is already complete: a one-counter automaton can be presented as a pushdown automaton with a bottom marker and one other stack symbol.

## Depends on

- [Büchi acceptance by a pushdown automaton on infinite words](buchi-pushdown-acceptance-on-infinite-words.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Universality for real-time Büchi one-counter automata](one-counter-universality-index-set.md)
- [The pushdown representation of a one-counter automaton](real-time-buchi-one-counter-automata.md)
- [The pushdown upper bound and change of alphabet](pushdown-index-coding-obligations.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, the pushdown representation following Definition 3.5, Theorem 3.9, Remarks 3.10–3.11 and Corollary 3.12, pp. 347, 349; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
