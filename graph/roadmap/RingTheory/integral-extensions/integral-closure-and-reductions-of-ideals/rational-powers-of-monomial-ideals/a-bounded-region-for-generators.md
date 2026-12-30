# A bounded region containing all minimal generators of a rational power

Let $I\subseteq R=K[x_1,\ldots,x_d]$ be a monomial ideal over a field, where $d\ge1$. For $p,q\in\mathbb Z_{>0}$ set $r=p/q$ and denote its rational power by $J_r=\{y\in R:y^q\in\overline{I^p}\}$. For any monomial ideal $J$, let $G(J)$ denote its minimal monomial generating set, with no generator divisible by a different one. The Newton **polytope** $\operatorname{np}(I)$ is the convex hull of the exponents in $G(I)$; the Newton **polyhedron** $\operatorname{NP}(I)$ uses the exponents of all monomials in $I$.

In $\mathbb R^d$ take the simplex $S_d=\{u:u_i\ge0\text{ for every }i,\ \sum_{i=1}^d u_i\le1\}$. For a set $B$ and scalar $t$, write $tB=\{tb:b\in B\}$; the sum of two sets consists of their pairwise vector sums. Form the bounded convex set

$$C(I,r)=r\operatorname{np}(I)+\left(d-\frac1q\right)S_d.$$

If $x^a\in G(J_r)$, then $a\in C(I,r)$. In the other direction, each nonnegative integer vector $a$ in $C(I,r)$ gives a monomial $x^a\in J_r$. Consequently

$$J_r=\bigl(x^a:a\in C(I,r)\cap\mathbb Z_{\ge0}^d\bigr).$$

This is a generating set, not a claim that all its elements are minimal. The denominator in the displayed region is the chosen $q$; the theorem does not require $p/q$ to be in lowest terms.

## Depends on

- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md), for the rational power and its lattice-point membership test.
- [Integral dependence over an ideal](../integral-over-an-ideal.md), for the integral closure of $I^p$.
- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md), for the sets $G(I)$ and $G(J_r)$.
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md), for generation of an ideal by a set of monomials.
- [Exponent vectors as integer vectors](../../../syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-polynomial-modules/nat-degree-to-int.md), for the nonnegative integer lattice.
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md), for the setwise sum of convex sets.

## Proof depends on

- [Rational powers from the lattice points of a Newton polyhedron](lattice-points-and-integral-closure.md), to test membership by the $q$th power.
- [The Newton polyhedron is the Newton polytope plus the nonnegative orthant](newton-polyhedron-from-the-minimal-generators.md), for the reverse containment.
- [An aggregate defect bound for the integral-closure generator](an-aggregate-defect-bound-for-the-integral-closure-generator.md), for the bound on the sum of the coordinate differences for $L=I^p$.
- [Each minimal generator of a rational power is close to one of an integral closure](generators-of-a-rational-power-and-of-the-integral-closure.md)
- [The convex hull of a finite set is compact](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md), for boundedness of the convex hull of finitely many generator exponents in Euclidean space.

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, [*Computing rational powers of monomial ideals*](https://doi.org/10.1016/j.jsc.2022.08.018), *Journal of Symbolic Computation* **116** (2023), 39–57. Locators in the authors’ [arXiv:2101.10462v2](https://arxiv.org/pdf/2101.10462v2): Definition 2.1, p. 2; Definition 2.2 and (2.1), p. 3; Definition 3.1 and Lemma 3.2, pp. 4–5; the unit simplex, Remark 3.3 and Lemma 3.4, p. 5; Theorem 3.5, (3.2) and Remark 3.6, p. 6. Dongre et al. recall (2.1) from Cooper–Embree–Hà–Hoefel.
