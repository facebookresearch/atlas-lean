# Cofiniteness for Büchi pushdown automata is Π¹₂-complete

Fix a finite input alphabet $X$ with at least two letters. In an effective numbering of nondeterministic Büchi pushdown automata over $X$, let $L(P_z)$ be the infinite words with a complete accepting run of the automaton of index $z$. The cofiniteness index set

$$
\{z\in\mathbb N : X^\omega\setminus L(P_z)\text{ is finite}\}
$$

is $\Pi^1_2$-complete. Thus it is in $\Pi^1_2$, and every $\Pi^1_2$ subset of $\mathbb N$ is its inverse image under a total computable injection. The complement here is relative to the infinite words over the fixed input alphabet; it may be empty.

Finkel states this as the pushdown counterpart of the one-counter cofiniteness theorem, just as for universality. One-counter automata are the restricted pushdown automata with a bottom marker and one additional stack symbol.

## Depends on

- [Büchi acceptance by a pushdown automaton on infinite words](buchi-pushdown-acceptance-on-infinite-words.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Cofiniteness for real-time Büchi one-counter automata](one-counter-cofiniteness-index-set.md)
- [The pushdown representation of a one-counter automaton](real-time-buchi-one-counter-automata.md)
- [The pushdown upper bound and change of alphabet](pushdown-index-coding-obligations.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, the pushdown representation following Definition 3.5, Remark 3.10 and Theorem 3.13 with Corollary 3.14, pp. 347, 349–350; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
