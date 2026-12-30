# Minimal generators of the integral closure lie near the Newton polytope

Let $L$ be a monomial ideal in $K[x_1,\ldots,x_d]$ over a field, where $d\ge1$, and let $\operatorname{np}(L)$ be the convex hull of the exponents of its minimal monomial generators. If $x^b$ is a minimal monomial generator of the integral closure $\overline L$, then there is $c\in\operatorname{np}(L)$ with

$$
0\le b_i-c_i<1\quad(1\le i\le d)\qquad\text{and}\qquad\sum_{i=1}^d(b_i-c_i)\le d-1 .
$$

For $d=1$ this says $b\in\operatorname{np}(L)$.

## Depends on

- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Integral dependence over an ideal](../integral-over-an-ideal.md)
- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md)

## Proof depends on

- [The Newton polyhedron is the Newton polytope plus the nonnegative orthant](newton-polyhedron-from-the-minimal-generators.md)
- [The convex hull of a finite set is compact](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)

## Expansion

Compare the statement with the cited lemma and remark, which bound the sum of the differences. The listed prerequisites suffice for the proof.

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, *Computing rational powers of monomial ideals*, *Journal of Symbolic Computation* **116** (2023), 39–57, <https://doi.org/10.1016/j.jsc.2022.08.018>; in the numbering of arXiv:2101.10462v2, Lemma 2.5(3) and Remark 3.3, pp. 3–5 (not read; unverified), for the question.
- The statement in this form is derived here.
