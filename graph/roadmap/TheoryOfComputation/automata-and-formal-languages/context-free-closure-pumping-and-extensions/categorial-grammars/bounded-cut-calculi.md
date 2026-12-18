# Type length and the bounded cut calculi

The *length* $\lVert A\rVert$ of a Lambek type $A$ is its total number of primitive-type occurrences:

$$
\lVert p_i\rVert=1,
\qquad
\lVert A\mathbin{\cdot}B\rVert
=\lVert A\backslash B\rVert
=\lVert A/B\rVert
=\lVert A\rVert+\lVert B\rVert.
$$

Fix $m\in\mathbb{N}$. The calculus $L\mathrm{cut}_m$ has as axioms exactly the Lambek-derivable sequents $A_1\cdots A_n\to B$ such that $n\leq 2$ and $\lVert A_i\rVert,\lVert B\rVert\leq m$ for every $i$; its only rule is cut. The calculus $L\mathrm{cut}^{-}_m$ has the same axioms and the same cut rule, restricted so that the left premise of every cut is an axiom.

## Depends on

- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

None.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 1.1, definition of type length, p. 429; Section 2, definitions of $L\mathrm{cut}_m$ and $L\mathrm{cut}^{-}_m$, p. 430.
