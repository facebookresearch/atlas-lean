# Arm bounds for critical crossing revealment

Use Euclidean distance on the embedded lattices. For $1\le r<R$, let $\alpha_2(r,R)$ be the critical probability of two disjoint arms, one open and one of the opposite color, from radius at most $r$ to radius at least $R$ about the origin in the full plane. Let $\alpha_1^+(r,R)$ be the probability of one open arm between those radii in a half-plane $M$, centered at a lattice vertex $v$ in $M$ at distance at most two from its boundary. On the triangular site lattice the opposite-color arm is a path of closed sites; for square bonds it is an open arm of the complementary dual configuration.

For critical triangular site percolation, the estimates of Schramm–Steif §3 are

$$\alpha_2(r,R)=(R/r)^{-1/4+o(1)},\qquad \alpha_1^+(r,R)=(R/r)^{-1/3+o(1)}$$

as $R/r\to\infty$. The half-plane and its reference vertex are fixed in this estimate. For critical square bond percolation, both of these arm probabilities are bounded above by $C(R/r)^{-c}$ for some $C,c>0$; no identification of their exponents with the triangular values is used.

## Depends on

- [Critical triangular site percolation law](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/critical-law.md)
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md)

## Proof depends on

- [Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$](../../percolation/conformal-invariance-of-percolation/percolation-interface-convergence-to-sle6.md)
- [Russo–Seymour–Welsh theorem, two-sided form](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-two-sided.md)
- [Polynomial decay of the one-arm bound from a geometric bound](../../percolation/crossings/russo-seymour-welsh-theory/polynomial-decay-from-geometric-decay-over-dyadi/roa-one-arm-polynomial.md)

## Proof sketch

In the triangular case, use the two-arm and half-plane one-arm exponents of Smirnov–Werner, obtained from the scaling limit and arm estimates for $\mathrm{SLE}_6$. The estimates recorded in Schramm–Steif (3.5) identify the exponents at a fixed inner scale; (3.6) is the two-radius form used here. In the square case, the box-crossing bounds give a positive probability bounded away from zero of a blocking dual circuit on each of a sequence of disjoint annuli. An open arm cannot coexist with such a circuit, so independence gives geometric decay in the number of scales, hence polynomial decay in $R/r$. The full-plane one-arm bound also bounds a two-arm event and a half-plane one-arm event by inclusion.

## Sources

- O. Schramm and J. E. Steif, [*Quantitative noise sensitivity and exceptional times for percolation*](https://doi.org/10.4007/annals.2010.171.619), Ann. of Math. (2) 171 (2010), 619–672, §3, definitions of $\alpha_2$ and $\alpha^+$, equations (3.5)–(3.6), and the square-lattice discussion immediately following (3.6); [arXiv:math/0504586](https://arxiv.org/abs/math/0504586).
- S. Smirnov and W. Werner, [*Critical exponents for two-dimensional percolation*](https://arxiv.org/abs/math/0109120v2), Math. Res. Lett. 8 (2001), 729–744, Theorems 3 and 4 for the triangular-lattice half-plane and full-plane exponents.
