# Negative grid values and negative tournament densities

Fix $s\ge 1$ and a real polynomial $p$ in $s$ variables. Form the [quantum digraph $f(p)$ by clearing the necklace denominators](quantum-digraph-denominator-clearing.md). Then

$$
\bigl(\exists\,r_1,\ldots,r_s\in\mathbb Z_{>0}:\ p(1/r_1,\ldots,1/r_s)<0\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists\,T:\ t(f(p),T)<0\bigr),
$$

where $T$ ranges over nonempty finite tournaments. The density of a quantum digraph is the same linear combination of the fractions of arc-preserving vertex maps from its constituent digraphs.

## Proof sketch

At a negative reciprocal tuple $u$, the penalty polynomial is negative at $(u,u^2)$, where squares are taken coordinatewise. By the inner inclusion of the necklace ratio lemma, there is one sequence of tournaments with positive denominators whose ratio pairs converge to all these coordinates simultaneously. Strict negativity persists by continuity. On such a tournament the factor clearing the denominators is positive, so $t(f(p),T)<0$.

Conversely, a negative tournament density rules out a zero denominator, since the construction has density zero there. Its ratio pairs lie in $\mathcal R$ by the outer inclusion of the ratio lemma. The positive clearing factor makes the penalty polynomial negative at these pairs. The penalty lemma then gives a negative value of $p$ on the reciprocal grid.

## Depends on

- [Clearing necklace denominators with a quantum digraph](quantum-digraph-denominator-clearing.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Proof depends on

- [Extremal ratios of tournament necklace densities](tournament-necklace-ratio-profile.md)
- [A penalty polynomial for the reciprocal parabola](reciprocal-parabola-penalty.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Lemma 3.6 and its proof, using both inclusions of Lemma 3.3 and Lemmas 3.4–3.5.
