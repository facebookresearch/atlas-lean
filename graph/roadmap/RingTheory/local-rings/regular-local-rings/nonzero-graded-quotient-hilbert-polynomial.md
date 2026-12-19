# Degree drop for a nonzero graded ideal quotient

Fix a [field](../../../Algebra/rings-and-fields/field.md) $k$, an integer $d \ge 1$, and a nonzero graded [ideal](../../commutative-rings/ideal.md) $I$ of the [polynomial ring](graded-polynomial-ring.md) $k[X_1, \ldots, X_d]$ graded by total degree.
Write $M$ for the [quotient](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md) $k[X_1, \ldots, X_d]/I$, a [graded module](graded-rings-and-modules.md) over $k[X_1, \ldots, X_d]$.
The [Hilbert function](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
$n \mapsto \dim_k(M_n)$ is eventually a [numerical polynomial](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md).
This polynomial is zero or has degree strictly less than $d-1$ (so for $d=1$ it is zero).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Graded rings, graded modules, and homogeneous elements](graded-rings-and-modules.md)
- [Polynomial ring graded by total degree](graded-polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
- [Graded Algebra](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)

## Proof depends on

- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)
- [Testing membership in a homogeneous ideal by degree](../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)

## Expansion

- Define a graded ideal of a [graded ring](graded-rings-and-modules.md) $S=\bigoplus_{d\ge0}S_d$: an ideal $I\subseteq S$ such that, for every $f\in I$, each homogeneous part of $f$ lies in $I$ (The Stacks project authors, 2026, Tag 00JM, Section 10.57, opening paragraph, which calls such an ideal homogeneous).
- Prove that the numerical polynomial of the [polynomial ring](graded-polynomial-ring.md) $k[X_1, \ldots, X_d]$ is
  $n \mapsto \binom{n-1+d}{d-1}$ for $d \geq 1$ (stated without proof in The Stacks project authors, 2026, Tag 00K3, proof of Lemma 10.58.10).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Example 10.58.9, tag 00K2, <https://stacks.math.columbia.edu/tag/00K2>.
- The Stacks Project, version a04446e (28 July 2026), Lemma 10.58.10 and its proof, tag 00K3, <https://stacks.math.columbia.edu/tag/00K3>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.57 (Proj of a graded ring), opening paragraph (homogeneous ideals), tag 00JM, <https://stacks.math.columbia.edu/tag/00JM>.
