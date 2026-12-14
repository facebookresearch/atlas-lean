# Cohomology of the units of an unramified extension of local fields

Let $K$ be a finite extension of $\mathbb{Q}_p$ and $L/K$ a finite unramified extension with Galois group $G$, and
let $U_L$ and $U_K$ be the unit groups of the rings of integers of $L$ and $K$. Then:

1. $\hat H^r(G, U_L) = 0$ for every $r \in \mathbb{Z}$;
2. the norm map $\mathrm{Nm}_{L/K} \colon U_L \to U_K$ is surjective.

Milne's proof. A uniformizer $\pi$ of $K$ stays a uniformizer of $L$, so $L^\times = U_L \cdot \pi^{\mathbb{Z}}$ is a
decomposition of $G$-modules with $G$ acting trivially on $\pi^{\mathbb{Z}} \cong \mathbb{Z}$. Hence $H^1(G, U_L)$ is a
direct summand of $H^1(G, L^\times)$, which is $0$ by [Hilbert's Theorem 90](../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md).
As $G$ is cyclic, [periodicity](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/nonempty-periodicity-iso.md)
reduces item 1 to $\hat H^0(G, U_L) = 0$, which is item 2. For item 2, with $l$ and $k$ the residue fields and
$U^{(m)} = 1 + \mathfrak{m}^m$, the quotients $U_L/U_L^{(1)}$ and $U_L^{(m)}/U_L^{(m+1)}$ are isomorphic as
$G$-modules to $l^\times$ and to $l$ (reduction modulo $\mathfrak{m}_L$, and $1 + a\pi^m \mapsto a$), and
$G \cong \mathrm{Gal}(l/k)$. The norm $l^\times \to k^\times$ is onto, since $\hat H^r(G, l^\times) = 0$ for all $r$ by
Hilbert's Theorem 90 and the Herbrand quotient $1$ of a finite module; the trace $l \to k$ is onto, since
$\hat H^r(G, l) = 0$ by the normal basis theorem for finite fields. Successive approximation then writes every
$u \in U_K$ as $\mathrm{Nm}_{L/K}(v)$ with $v = \lim_m v_0 v_1 \cdots v_m$, $v_i \in U_L^{(i)}$, using the
completeness of $L$.

## Depends on

- [Partial residue-field equivalence for complete finite DVR extensions](../../../RingTheory/ramification/unramified-extensions-and-residue-field-extensio/residue-field-partial-equivalence-packag.md), for a finite unramified extension $L/K$, Galois with $G \cong \mathrm{Gal}(l/k)$
- [Tate cohomology groups of a finite group](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), for $\hat H^r(G, U_L)$

## Proof depends on

- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md), for $H^1(G, L^\times) = 0$ and $H^1(G, l^\times) = 0$
- [Periodicity of Tate cohomology for finite cyclic groups](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/nonempty-periodicity-iso.md), for the reduction to $\hat H^0$ and $H^1$
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for cohomology commuting with products of $G$-modules (its item 5)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Propositions III.1.1 and III.1.2 with Lemmas III.1.3–1.5 and
  their proofs (pp. 97–98), citing Propositions II.1.22, II.1.24, II.1.25 and II.3.4 and Lemma II.3.8.
