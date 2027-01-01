# Restriction and Frobenius for the finite local Artin maps

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, and fix an algebraic closure
of $K$. For each finite abelian extension $L/K$ in it, let $\mathrm{rec}_{L/K}(a)$ be the image
of $a\in K^\times$ in $\mathrm{Gal}(L/K)$ under the norm quotient map followed by the inverse
of the degree $-2$ isomorphism for the local fundamental class.

These maps are compatible with restriction: for every intermediate field $E$ and every
$a \in K^\times$,

$$\mathrm{rec}_{L/K}(a)|_E = \mathrm{rec}_{E/K}(a).$$

On each unramified $L/K$ they satisfy

$$\mathrm{rec}_{L/K}(a) = \mathrm{Frob}_{L/K}^{\mathrm{ord}_K(a)}.$$

Here $\mathrm{ord}_K$ is the valuation taking a uniformizer to $1$, and the arithmetic Frobenius
$\mathrm{Frob}_{L/K}$ induces $x\mapsto x^q$ on the residue field of $L$, where $q$ is the
size of the residue field of $K$. The resulting map to the Galois group of the maximal abelian
extension is the [local Artin map](local-class-field-theory.md).

## Expansion

The compatibility for a tower of abelian extensions and the Frobenius formula for an unramified
extension are separate requirements on the family of maps.

## Depends on

- [The local fundamental class and Tate's isomorphism](local-fundamental-class.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Existence and uniqueness of the Frobenius element under trivial inertia](../../../RingTheory/ramification/frobenius-elements/frobenius-elements-under-trivial-inertia/exists-unique-of-inertia-eq-bot.md)

## Proof depends on

- [The cup-product formula for local reciprocity](local-cup-product-formula.md)
- [The local invariant map](local-invariant-map.md), for the invariant on inflated classes
- [Cup products in Tate cohomology](../../../RepresentationTheory/group-cohomology/cup-products/cup-products-in-tate-cohomology.md), for compatibility of the ordinary cup product with inflation
- [A finite abelian group is isomorphic to its dual group](../../../GroupTheory/abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)
- [Tate cohomology and norms of units in an unramified extension](unramified-unit-cohomology.md)

## Sources

3.3, for which Milne's footnote 3 says that the argument given there does not appear to be correct and that the statement follows from Proposition III.3.6; Lemma III.3.7; also Proposition III.1.9; Theorem III.3.4:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
