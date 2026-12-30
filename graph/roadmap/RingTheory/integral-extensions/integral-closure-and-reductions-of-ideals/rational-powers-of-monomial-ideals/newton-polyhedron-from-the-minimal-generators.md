# The Newton polyhedron is the Newton polytope plus the nonnegative orthant

Let $I$ be a monomial ideal in the polynomial ring $K[x_1,\ldots,x_d]$ over a field, where $d\ge1$. Let $\operatorname{np}(I)\subset\mathbb R^d$ be the convex hull of the exponents of the minimal monomial generators of $I$, and let $\operatorname{NP}(I)\subseteq\mathbb R^d$ be the convex hull of the exponents of all monomials in $I$. Then

$$
\operatorname{NP}(I)=\operatorname{np}(I)+\mathbb R_{\ge0}^d .
$$

For $I=0$ both sides are empty.

## Depends on

- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md), for the Newton polyhedron

## Proof depends on

- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)

## Expansion

Compare the statement with the cited equation. The listed prerequisites suffice for the proof.

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, *Computing rational powers of monomial ideals*, *Journal of Symbolic Computation* **116** (2023), 39–57, <https://doi.org/10.1016/j.jsc.2022.08.018>; in the numbering of arXiv:2101.10462v2, Definition 2.1, p. 2, and (2.1), p. 3 (not read; unverified), for the two convex sets and for the equality, respectively.
