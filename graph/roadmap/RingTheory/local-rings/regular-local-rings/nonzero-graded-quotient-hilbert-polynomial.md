# Degree drop for a nonzero graded ideal quotient

Let $k$ be a field. Suppose that
$I \subseteq k[X_1, \ldots, X_d]$ is a nonzero graded ideal, and let
$M = k[X_1, \ldots, X_d]/I$ be the quotient
[graded module](graded-rings-and-modules.md).
The [Hilbert function](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
$n \mapsto \dim_k(M_n)$ is eventually a numerical polynomial.
This polynomial has degree strictly less than $d-1$, or is zero if $d=1$.

A function $h$ with values in $\mathbb Z$, defined for all sufficiently large integers
$n$, is a numerical polynomial if there are an integer $r \geq 0$ and
$a_0, \ldots, a_r \in \mathbb Z$ such that

$$
h(n) = \sum_{i=0}^r \binom{n}{i} a_i
$$

for all sufficiently large $n$.

## Depends on

- [Graded rings, graded modules, and homogeneous elements](graded-rings-and-modules.md)
- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Proof depends on

- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
- [Testing membership in a homogeneous ideal by degree](../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Homogeneous generators characterize homogeneous ideals](../../commutative-rings/homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md)
- The polynomial-ring numerical-polynomial formula in Lemma 10.58.10, tag 00K3.
- The homogeneous-element dimension estimate and binomial-polynomial degree bound in the proof of Lemma 10.58.10, tag 00K3.

## Expansion

- Define [graded ideals and graded quotient rings](graded-rings-and-modules.md#expansion).
- Define multivariate polynomial rings and their grading by total degree.
- Prove that the numerical polynomial of $k[X_1, \ldots, X_d]$ is
  $n \mapsto \binom{n-1+d}{d-1}$ for $d \geq 1$.
- Prove the [eventual numerical-polynomial property of finitely generated graded modules](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md).
- Treat the case $d=0$ separately in the degree assertion.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Definition 10.58.3, tag 00JX, <https://stacks.math.columbia.edu/tag/00JX>.
- The Stacks Project, version a04446e (28 July 2026), Example 10.58.9, tag 00K2, <https://stacks.math.columbia.edu/tag/00K2>.
- The Stacks Project, version a04446e (28 July 2026), Lemma 10.58.10 and its proof, tag 00K3, <https://stacks.math.columbia.edu/tag/00K3>.
