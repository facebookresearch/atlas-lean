# Piccirillo's trace-equivalence bridge from Rasmussen's s-invariant to the Conway knot

Although the Conway knot $C = 11n34$ itself has $s(C) = 0$, Piccirillo constructed a knot $K'$ with diffeomorphic zero-framed trace $X_0(K') \cong X_0(C)$ and nonzero Rasmussen invariant $|s(K')| = 2$, deducing that $C$ is not smoothly slice.

**Theorem (Piccirillo 2020, Theorem 1.1 and Sections 3-4).** Let $C = 11n34$ be the Conway knot (which is topologically slice since its Alexander polynomial is $\Delta_C(t) = 1$, and satisfies $s(C) = 0$, so Rasmussen's invariant cannot obstruct the smooth sliceness of $C$ directly). There exists an explicit smooth knot $K' \subset S^3$ such that:

1. **Trace equivalence:** The zero-framed knot traces $X_0(K')$ and $X_0(C)$ are orientation-preserving diffeomorphic ($X_0(K') \cong X_0(C)$), constructed from a dualizable $3$-component link $L = R \cup B \cup G$ via $2$-handle slides and Kirby calculus.
2. **Non-vanishing Rasmussen invariant:** Computing the Khovanov/Lee homology of $K'$ yields $|s(K')| = 2 \ne 0$.
3. **Non-sliceness bridge:** By Rasmussen's slice-genus bound, $g_4(K') \ge |s(K')|/2 = 1 > 0$, so $K'$ is not smoothly slice; applying the trace embedding lemma then deduces [The Conway knot is not smoothly slice (Piccirillo)](../slice-knots/conway-knot-not-smoothly-slice.md) (demonstrating also that Rasmussen's $s$-invariant is not invariant under zero-trace diffeomorphism, since $s(C) = 0 \ne s(K')$).

## Depends on

- [Zero-framed knot trace and the trace embedding lemma for smooth sliceness](knot-trace-and-trace-equivalence-sliceness.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [The Conway knot](../knots-links-and-ambient-isotopy/conway-knot.md)
- [The Conway knot is topologically slice](../slice-knots/conway-knot-topologically-slice.md)
- [The Conway knot is not smoothly slice (Piccirillo)](../slice-knots/conway-knot-not-smoothly-slice.md)

## Proof depends on

- [Zero-framed knot trace and the trace embedding lemma for smooth sliceness](knot-trace-and-trace-equivalence-sliceness.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)

## Expansion

Decompose into: (1) Piccirillo's dualizable $3$-component link $L = R \cup B \cup G$ whose associated $4$-manifold $X_L$ admits two handle decompositions yielding $X_0(C)$ and $X_0(K')$ after a single handle slide (Piccirillo 2020, Section 3); (2) explicit diagram/braid specification of the resulting knot $K'$ and proof of the Kirby-calculus diffeomorphism $X_0(C) \cong X_0(K')$; and (3) certified combinatorial computation of the Lee spectral sequence / Rasmussen invariant of $K'$ proving $|s(K')| = 2$ (Piccirillo 2020, Section 4).

## Sources

- L. Piccirillo, *The Conway knot is not slice*, Ann. of Math. (2) 191 (2020), no. 2, 581-591, Theorem 1.1 and Sections 3-4, [doi:10.4007/annals.2020.191.2.5](https://doi.org/10.4007/annals.2020.191.2.5).
