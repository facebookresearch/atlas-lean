# The local invariant map

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, or $\mathbb{R}$ or $\mathbb{C}$.
Fix an algebraic closure $\overline K$. For a finite extension $F/K$ in $\overline K$, including
$F=K$, write

$$\mathrm{Br}(F) = H^2(\mathrm{Gal}(\overline K/F),\overline K^\times),$$

using continuous cochains and discrete coefficients. There is a canonical injective homomorphism

$$\mathrm{inv}_K \colon \mathrm{Br}(K) \longrightarrow \mathbb{Q}/\mathbb{Z}.$$

It is an isomorphism for non-archimedean $K$ and has image $\tfrac12\mathbb{Z}/\mathbb{Z}$ for
$K=\mathbb{R}$. For $K=\mathbb{C}$ the domain is zero. These are the local invariants in the
[Brauer–Hasse–Noether exact sequence](../../arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
when the fields are completions of a number field.

For any finite Galois extension $L/K$ in $\overline K$ of degree $n$ with group $G$,
restriction $\mathrm{Res}\colon \mathrm{Br}(K)\to\mathrm{Br}(L)$ satisfies

$$\mathrm{inv}_L(\mathrm{Res}(x)) = n\,\mathrm{inv}_K(x) \qquad (x \in \mathrm{Br}(K)).$$

Inflation to $\mathrm{Br}(K)$ followed by $\mathrm{inv}_K$ identifies $H^2(G,L^\times)$ with
$\tfrac1n\mathbb{Z}/\mathbb{Z}$. We also write $\mathrm{inv}_K$ for this composite.

## Expansion

Separate the construction on unramified extensions, the compatibility with restriction and
the identification of the relative group $H^2(G,L^\times)$.

## Depends on

- [Cohomology of a profinite group with discrete coefficients](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Inflation, restriction and conjugation](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md)

## Proof depends on

- [Tate cohomology and norms of units in an unramified extension](unramified-unit-cohomology.md)
- [Herbrand quotients of a cyclic extension of local fields](local-herbrand-quotients.md)
- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md), for $H^1(G,L^\times)=0$
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for inflation–restriction
- [Cohomology as a direct limit over finite quotients](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md)

## Sources

Theorem III.2.1, and Section VIII.4 for $\mathbb{R}$:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
