# Degree drop for a nonzero graded ideal quotient

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md). Suppose that
$I \subseteq k[X_1, \ldots, X_d]$ is a nonzero graded [ideal](../../commutative-rings/ideal.md), and let
$M = k[X_1, \ldots, X_d]/I$ be the [quotient](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)
[graded module](graded-rings-and-modules.md).
The [Hilbert function](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
$n \mapsto \dim_k(M_n)$ is eventually a [numerical polynomial](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md).
This polynomial has degree strictly less than $d-1$, or is zero if $d=1$.

## Depends on

- [Graded rings, graded modules, and homogeneous elements](graded-rings-and-modules.md)
- [Polynomial ring graded by total degree](graded-polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
- [Graded Algebra](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)

## Proof depends on

- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
- [Testing membership in a homogeneous ideal by degree](../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Homogeneous generators characterize homogeneous ideals](../../commutative-rings/homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md)

## Expansion

- Define a graded ideal of a graded ring $S=\bigoplus_{d\ge0}S_d$: an ideal $I\subseteq S$ with $I=\bigoplus_{d\ge0}(I\cap S_d)$ (used without proof in The Stacks project authors, 2026, Tag 00K3, Lemma 10.58.10).
- Prove that the numerical polynomial of $k[X_1, \ldots, X_d]$ is
  $n \mapsto \binom{n-1+d}{d-1}$ for $d \geq 1$ (The Stacks project authors, 2026, Tag 00K3, proof of Lemma 10.58.10).
- Prove that for $d=0$ the numerical polynomial $n \mapsto \dim_k(M_n)$ is zero (The Stacks project authors, 2026, Tag 00K3, Lemma 10.58.10).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Example 10.58.9, tag 00K2, <https://stacks.math.columbia.edu/tag/00K2>.
- The Stacks Project, version a04446e (28 July 2026), Lemma 10.58.10 and its proof, tag 00K3, <https://stacks.math.columbia.edu/tag/00K3>.
