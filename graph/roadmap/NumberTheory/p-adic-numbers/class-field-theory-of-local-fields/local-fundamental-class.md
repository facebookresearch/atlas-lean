# The local fundamental class and Tate's isomorphism

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, and let $L/K$ be a finite
Galois extension of degree $n$ with group $G$. The local fundamental class is the unique
$u_{L/K} \in H^2(G,L^\times)$ with $\mathrm{inv}_K(u_{L/K}) = 1/n + \mathbb{Z}$.

For every integer $r$, cup product with this class is an isomorphism of Tate cohomology groups

$$\hat H^r(G,\mathbb{Z}) \xrightarrow{\;x \mapsto x \cup u_{L/K}\;}
\hat H^{r+2}(G,L^\times),$$

where $G$ acts trivially on $\mathbb{Z}$ and by field automorphisms on $L^\times$. In degree
$r=-2$ this is an isomorphism

$$G^{\mathrm{ab}} \longrightarrow K^\times/\mathrm{Nm}_{L/K}(L^\times)$$

from the abelianization of $G$ to the quotient by the field norms. Its inverse is the finite
local Artin map $\mathrm{rec}_{L/K}$. For abelian $G$ the target of $\mathrm{rec}_{L/K}$ is
$G$ itself, as in the [local reciprocity law](local-class-field-theory.md).

## Expansion

Give the degree $-2$ identification with the abelianization and the degree $0$ identification
with the norm quotient their own statements.

## Depends on

- [The local invariant map](local-invariant-map.md), for the normalization of $u_{L/K}$
- [Tate cohomology groups of a finite group](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md)
- [Cup products in Tate cohomology](../../../RepresentationTheory/group-cohomology/cup-products/cup-products-in-tate-cohomology.md)
- [Abelianization of a group](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md)
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md)
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for Tate's theorem
- [Norm as a product over the embeddings of a separable extension](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/norm-product-of-embeddings.md)

## Sources

Theorem II.3.11; Theorem III.3.1:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
