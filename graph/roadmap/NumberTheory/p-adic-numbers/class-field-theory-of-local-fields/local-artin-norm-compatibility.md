# Norm compatibility of the local Artin map

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, and take all extensions in a fixed
algebraic closure. Write $\mathrm{Nm}_{E/K}$ for the field norm of a finite extension $E/K$.
Use the arithmetic normalization of local reciprocity: a uniformizer acts on unramified extensions
by the Frobenius that raises residues to the power given by the residue field size.

For a finite Galois extension $L/K$ and an intermediate field $E$, let
$\iota^{\mathrm{ab}}\colon \mathrm{Gal}(L/E)^{\mathrm{ab}}\to \mathrm{Gal}(L/K)^{\mathrm{ab}}$
be induced by inclusion. For $F\in\{E,K\}$, write $\mathrm{rec}_{L/F}$ for the map on $F^\times$ obtained
by passing to the quotient by $\mathrm{Nm}_{L/F}(L^\times)$ and then applying the inverse of cup
product in Tate degree $-2$ with the local fundamental class of invariant $1/[L:F]\bmod\mathbb{Z}$. Then

$$
\iota^{\mathrm{ab}}\bigl(\mathrm{rec}_{L/E}(b)\bigr)
=\mathrm{rec}_{L/K}\bigl(\mathrm{Nm}_{E/K}(b)\bigr)\qquad(b\in E^\times).
$$

For the maps $\mathrm{rec}_F\colon F^\times\to\mathrm{Gal}(F^{\mathrm{ab}}/F)$ on maximal abelian
extensions, let $K'/K$ be any finite extension, not necessarily Galois. For every finite abelian
extension $M/K$ and every $b\in K'^\times$ the two actions on $M$ agree:

$$
\left.\mathrm{rec}_{K'}(b)\right|_M
=\left.\mathrm{rec}_K\bigl(\mathrm{Nm}_{K'/K}(b)\bigr)\right|_M.
$$

## Depends on

- [The local Artin map](local-class-field-theory.md), for the maps on maximal abelian extensions
- [Local class field theory: cohomology and the existence theorem](local-class-field-theory-cohomology.md), items 2–3, for the finite Galois maps, including the nonabelian case
- [Cup products in Tate cohomology](../../../RepresentationTheory/group-cohomology/cup-products/cup-products-in-tate-cohomology.md), for the defining isomorphism
- [Abelianization of a group](../../../GroupTheory/commutators-and-engel-conditions/abelianization.md), for the map induced by inclusion
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md), for field norms

## Proof depends on

- [Restriction of the local fundamental class](restriction-of-local-fundamental-class.md), for the compatibility of the classes used in the two cup products
- [Restriction, corestriction, inflation and Tate's theorem](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for corestriction in degree $-2$ and compatibility with cup products

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  Theorem I.1.1; Proposition II.3.2(a); Lemma III.2.7, (31), Theorem III.3.1 and the discussion following it;
  Lemma III.3.2, left diagram (stated without proof); I.1, p. 25, norm diagram and I.1.15;
  proof of Lemma VII.8.4(b), local diagram for the compositum.
- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), Theorem A(ii), Theorems 5.15 and 6.15, for restriction to the maximal abelian extension.
  Theorem A(i) and §2.2 use the inverse convention on both sides (geometric Frobenius).
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
