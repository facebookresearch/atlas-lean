# The cup-product formula for local reciprocity

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, or $\mathbb{R}$ or $\mathbb{C}$.
Let $L/K$ be a finite abelian extension with Galois group $G$. Write $\mathrm{rec}_{L/K}(a)$ for
the image of the norm class of $a \in K^\times$ under the finite local Artin map. For
non-archimedean $K$ this map is the inverse of cup product with the
[local fundamental class](local-fundamental-class.md) in degree $-2$. For $\mathbb{C}/\mathbb{R}$
it is the isomorphism from $\mathbb{R}^\times/\mathbb{R}_{>0}$ to
$\mathrm{Gal}(\mathbb{C}/\mathbb{R})$ that sends the negative class to complex conjugation.
For $L=K$ it is the trivial map.

Give $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{Q}/\mathbb{Z}$ the trivial $G$-action. Let
$\delta \colon H^1(G,\mathbb{Q}/\mathbb{Z}) \to H^2(G,\mathbb{Z})$ be the connecting map for
$0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$. For every character
$\chi \colon G \to \mathbb{Q}/\mathbb{Z}$ and every $a \in K^\times$,

$$\chi(\mathrm{rec}_{L/K}(a)) = \mathrm{inv}_K(a \cup \delta\chi).$$

Here $a$ represents a class in $H^0(G,L^\times)$, $\chi$ represents a class in
$H^1(G,\mathbb{Q}/\mathbb{Z})$, and the cup product takes values in $H^2(G,L^\times)$.

## Expansion

Distinguish the formula for a non-archimedean field from the order-two pairing at a real place.

## Depends on

- [The local fundamental class and Tate's isomorphism](local-fundamental-class.md)
- [The local invariant map](local-invariant-map.md)
- [Cohomology of a finite group with discrete coefficients](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-a-finite-group-with-discrete-coefficients.md)
- [Cup products in Tate cohomology](../../../RepresentationTheory/group-cohomology/cup-products/cup-products-in-tate-cohomology.md), for the ordinary product in degrees $0$ and $2$
- [The long exact cohomology sequence](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md), for $\delta$

## Proof depends on

- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for the character identification and cyclic periodicity by cup product
- [Periodicity of Tate cohomology for finite cyclic groups](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/nonempty-periodicity-iso.md)
- [Herbrand quotients of a cyclic extension of local fields](local-herbrand-quotients.md), for the degree-zero group at a real place

## Sources

Proposition III.3.6, which refers to Serre for the proof; 1.6 of Chapter I; Remark II.3.5:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
