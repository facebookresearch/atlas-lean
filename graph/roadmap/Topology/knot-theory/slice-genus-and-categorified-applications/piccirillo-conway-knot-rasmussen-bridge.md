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

- Prove that if $L=B\cup G\cup R$ is a three-component link in $S^3$ such that $B\cup R$ is isotopic to $B$ together with a meridian of $B$, $G\cup R$ is isotopic to $G$ together with a meridian of $G$, and $\operatorname{lk}(B,G)=0$, then the $4$-manifold $X$ obtained by taking $R$ as a $1$-handle in dotted-circle notation and $B$, $G$ as attaching circles of $0$-framed $2$-handles is diffeomorphic to the zero-framed traces $X_0(K)$ and $X_0(K')$ of the two knots obtained by sliding $G$ over $B$, respectively $B$ over $G$, off the disc bounded by $R$ and cancelling (Piccirillo, 2018, arXiv:1808.02923v1, Section 3, Theorem 3.1 and its proof, p. 4; published as Ann. of Math. (2) 191 (2020)).
- Prove that for every knot $K$ of unknotting number one there is such a link $L$ whose $4$-manifold $X$ is diffeomorphic to $X_0(K)$ (Piccirillo, 2018, arXiv:1808.02923v1, Section 3, Proposition 3.2 and its proof, pp. 4–5; published as Ann. of Math. (2) 191 (2020)).
- Prove that the knot $K'$ of Figure 2 of the source has $X_0(K')\cong X_0(C)$ (Piccirillo, 2018, arXiv:1808.02923v1, Proposition 1.4 and Figure 2, p. 3, and its proof in Section 3 with Figure 4, pp. 5 and 8; published as Ann. of Math. (2) 191 (2020)).
- Prove that the rational Khovanov homology of $K'$ is as in Table 1 of the source, so that its Lee homology, supported in homological grading $0$, gives $s(K')\in\{0,2\}$ (Piccirillo, 2018, arXiv:1808.02923v1, Section 4, proof of Theorem 1.5 and Table 1, pp. 5–6; published as Ann. of Math. (2) 191 (2020)).
- Prove that a generator of $\mathrm{Kh}^{0,3}(K')$ survives to the last page of the Lee spectral sequence, since the higher differentials have bidegree $(1,4(n-1))$ and $\mathrm{Kh}(K')$ has no generators in bidegrees $(1,4(n-1)+3)$ or $(-1,-4(n-1)-3)$ for $n\ge2$, so that $s(K')=2$ (Piccirillo, 2018, arXiv:1808.02923v1, Section 4, proof of Theorem 1.5, p. 6; published as Ann. of Math. (2) 191 (2020)).

## Sources

- L. Piccirillo, *The Conway knot is not slice*, Ann. of Math. (2) 191 (2020), no. 2, 581-591, Theorem 1.1 and Sections 3-4, [doi:10.4007/annals.2020.191.2.5](https://doi.org/10.4007/annals.2020.191.2.5).
