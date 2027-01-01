# Strict unit-box control for minimal integral monomials

Let $L$ be a monomial ideal in $K[x_1,\ldots,x_d]$ over a field $K$, with $d\ge 1$. Write $\operatorname{np}(L)\subseteq\mathbb R^d$ for the convex hull of the exponent vectors of the minimal monomial generators of $L$.

Suppose $x^b$ is a minimal monomial generator of the integral closure $\overline L$, where $b\in\mathbb Z_{\ge 0}^d$. For $L=0$ there is no such generator. Set

$$
C=\{c\in\operatorname{np}(L): c_i\le b_i\text{ for }1\le i\le d\}.
$$

Then $C$ is nonempty and compact, and every $c\in C$ satisfies

$$
0\le b_i-c_i<1\qquad(1\le i\le d).
$$

## Depends on

- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Integral dependence over an ideal](../integral-over-an-ideal.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md), at power one.
- [The Newton polyhedron is the Newton polytope plus the nonnegative orthant](newton-polyhedron-from-the-minimal-generators.md)
- [The convex hull of a finite set is compact](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md)

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, *Computing rational powers of monomial ideals*, *Journal of Symbolic Computation* **116** (2023), 39–57, <https://doi.org/10.1016/j.jsc.2022.08.018>; in the numbering of arXiv:2101.10462v2, Lemma 2.5(3) and Remark 3.3, pp. 3–5 (not read; unverified), for the question.
- The statement in this form is derived here.
