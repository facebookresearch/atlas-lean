# Clearing necklace denominators with a quantum digraph

Let $s\ge 1$ and let $p$ be an integer polynomial in $s$ variables. Write $\bar p$ for its [penalty polynomial](reciprocal-parabola-penalty.md). For each $i$, take the [necklaces](symmetrized-necklace-digraphs.md) for this $s$. In a nonempty finite tournament $T$ let $A_i,B_i,C_i$ denote their homomorphism densities at lengths $4,8,12$, respectively. A density is the fraction of all vertex maps that preserve every arc.

There is an effectively constructible quantum digraph $f(p)$, a finite formal linear combination of finite digraphs with integer coefficients, with the following properties:

- If every $A_i>0$, set $x_i=B_i/A_i^2$ and $y_i=C_i/A_i^3$. Then $t(f(p),T)$ has the same sign as $\bar p(x,y)$, including when that value is zero.
- If some $A_i=0$, then $t(f(p),T)=0$. This case does not require evaluating any ratio.

Here a quantum digraph is evaluated by taking the same linear combination of the densities of its constituent digraphs. The reduction clears the denominators in the substituted penalty polynomial, then represents products of densities by disjoint unions: a vertex map from a disjoint union preserves arcs exactly when its restriction to each component does. For integer input the penalty polynomial has integer coefficients, and writing these products as densities of digraphs introduces no noninteger coefficient.

## Depends on

- [A penalty polynomial for the reciprocal parabola](reciprocal-parabola-penalty.md)
- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §1 (disjoint unions), Lemma 3.5 (quantum digraph encoding), proof of Lemma 3.6 (positive and zero denominator cases), and proof of Theorem 1.4 (integer-polynomial inputs).
