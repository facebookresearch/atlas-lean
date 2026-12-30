# Testing graded factoriality in the degree-zero part of a localization

Let $A$ be a commutative Noetherian ring and $K$ an abelian group written additively. Let $R=\bigoplus_{w\in K}R_w$ be a commutative $K$-graded $A$-algebra: scalars have degree zero and $R_vR_w\subseteq R_{v+w}$. Assume that two nonzero homogeneous elements never multiply to zero. No torsion-free hypothesis is placed on $K$.

A **$K$-prime** is a homogeneous nonunit $p\ne0$ such that, whenever $g,h$ are homogeneous and $p\mid gh$, one has $p\mid g$ or $p\mid h$. Call $R$ **factorially $K$-graded** if every homogeneous element that is neither zero nor a unit can be expressed as a product of $K$-primes.

Suppose $m\ge1$ and $R=A[f_1,\ldots,f_m]$ with each algebra generator $f_i$ a $K$-prime. Let $S$ consist of products of the $f_i$, allowing repetitions and the empty product. In the localization, a nonzero homogeneous fraction $r/s$ has degree $\deg(r)-\deg(s)$. Thus $(S^{-1}R)_0$ consists of fractions admitting a numerator of the same degree as the denominator, together with zero.

**Bechtold, Theorem 1.1.** Factoriality with respect to the $K$-grading of $R$ is equivalent to the ordinary UFD property of $(S^{-1}R)_0$. The two factorization tests take place in different rings: ordinary factorization is required only in the degree-zero subring *after* localization, and $K$-primality in $R$ tests only homogeneous products.

## Depends on

- The [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $K$ indexes the degrees, while the [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) $A$ supplies the scalars.
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md) gives the divisibility test, applied on the left to the multiplicative monoid of homogeneous elements and zero.
- [Unique factorization tested by products of primes](../prime-factor-test.md) describes the ordinary factorization condition on the right, applied to the multiplicative monoid of the degree-zero domain.
- $R=A[f_1,\ldots,f_m]$ is a [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) over $A$.
- [Unit](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units and nonunits in the definitions of $K$-prime and factorially $K$-graded.
- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) gives the commutative rings and algebras $A$, $R$ and $(S^{-1}R)_0$.
- [Domain](../../../../Algebra/rings-and-fields/domain.md) gives the integral domain that the UFD property of $(S^{-1}R)_0$ presupposes.

## Proof depends on

- [The monoid of homogeneous elements of a graded ring](monoid-of-homogeneous-elements.md), for $K$-primes and units.
- [Homogeneous elements of a localization at homogeneous elements](homogeneous-elements-of-a-localization.md), for the grading of $S^{-1}R$ and for graded factoriality after localization; Bechtold, Proposition 2.1.
- [A finitely generated commutative algebra over a Noetherian commutative ring is Noetherian](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra-noetherian.md), for $R$.
- [Homogeneous elements of a Noetherian graded ring are products of homogeneous irreducibles](homogeneous-factorization-into-irreducibles.md); Bechtold, Lemma 2.2.
- [Nagata's criterion for homogeneous elements](nagata-criterion-for-homogeneous-elements.md), for the descent from $S^{-1}R$ to $R$; Bechtold, Lemma 2.3.
- [Graded factoriality and unique factorization in degree zero](graded-factoriality-in-degree-zero.md), applied to $S^{-1}R$, where products of the inverted generators give homogeneous units of all degrees that occur; Bechtold, Lemma 2.4.

## Related results

- [Nagata’s criterion for localization at a family of primes](../nagata-prime-generated.md) tests ordinary unique factorization in a domain using the full localization; Bechtold’s test singles out its degree-zero subring.

## Sources

- Benjamin Bechtold, *Factorially graded rings and Cox rings*, *Journal of Algebra* **369** (2012), 351–359. DOI: `10.1016/j.jalgebra.2012.07.030`. Locators for [arXiv:1201.3773v1](https://arxiv.org/pdf/1201.3773v1): standing conventions, definitions and Theorem 1.1 on p. 1; grading of a localization on p. 2; Proposition 2.1 and Lemmas 2.2–2.3 on p. 3; Lemma 2.4 and the localization argument on p. 4.
