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
- [Lee's theorem on the dimension and canonical basis of Lee homology](../lee-deformation-and-rasmussen-invariant/lee-homology-dimension-and-basis-theorem.md): the Lee homology of $K'$ is two-dimensional and sits in homological degree $0$.
- [Lee spectral sequence from Khovanov homology to Lee homology](../lee-deformation-and-rasmussen-invariant/lee-spectral-sequence.md): the higher differentials out of $\mathrm{Kh}^{0,3}(K')$ land in bidegrees where $\mathrm{Kh}(K')$ vanishes.
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md): the surviving quantum degrees in homological degree $0$ are $s(K')\pm1$.

## Expansion

Decompose into: (1) Piccirillo's dualizable $3$-component link $L = R \cup B \cup G$ whose associated $4$-manifold $X_L$ admits two handle decompositions yielding $X_0(C)$ and $X_0(K')$ after a single handle slide (Piccirillo 2020, Section 3); (2) explicit diagram/braid specification of the resulting knot $K'$ and proof of the Kirby-calculus diffeomorphism $X_0(C) \cong X_0(K')$; and (3) certified combinatorial computation of the Lee spectral sequence / Rasmussen invariant of $K'$ proving $|s(K')| = 2$ (Piccirillo 2020, Section 4).

- Prove that for a three-component link $L=B\cup G\cup R$ in $S^3$ such that $B\cup R$ is isotopic to $B$ together with a meridian of $B$, $G\cup R$ is isotopic to $G$ together with a meridian of $G$, and $\operatorname{lk}(B,G)=0$, with $X$ the $4$-manifold obtained by taking $R$ as a $1$-handle in dotted-circle notation and $B$, $G$ as attaching circles of $0$-framed $2$-handles, $X$ is diffeomorphic to the zero-framed trace $X_0(K')$ of the knot $K'$ obtained by sliding $G$ over $B$ off the disc bounded by $R$ and cancelling the $2$-handle attached along $B$ with the $1$-handle (Piccirillo, 2018, arXiv:1808.02923v1, Section 3, Theorem 3.1 and its proof, p. 4).
- Prove that for such a link, $X$ is also diffeomorphic to $X_0(K)$ for the knot $K$ obtained in the same way with the roles of $B$ and $G$ reversed (Piccirillo, 2018, arXiv:1808.02923v1, Section 3, proof of Theorem 3.1, p. 4).
- Prove that every knot with a positive unknotting crossing has such a link $L$ whose $4$-manifold $X$ is diffeomorphic to its zero-framed trace (Piccirillo, 2018, arXiv:1808.02923v1, Section 3, Proposition 3.2 and its proof, pp. 4–5).
- Prove that every knot with a negative unknotting crossing has such a link $L$ whose $4$-manifold $X$ is diffeomorphic to its zero-framed trace (stated without proof in Piccirillo, 2018, arXiv:1808.02923v1, Section 3, proof of Proposition 3.2, p. 5).
- Prove that the handle moves of Figure 4 (a)–(o) of the source, namely handle slides, isotopies and the cancellation of one $1$-handle/$2$-handle pair, take a handle diagram of $X_0(C)$ to the zero-framed handle diagram of the knot $K'$ of Figure 2 (Piccirillo, 2018, arXiv:1808.02923v1, proof of Proposition 1.4 with Figures 2 and 4, pp. 3, 5 and 8–9).
- Prove that for every knot $K$, $H^i_{\mathrm{Lee}}(K)=0$ for $i\ne0$ and $H^0_{\mathrm{Lee}}(K)\cong\mathbb Q^2$ ([Lee's theorem on the dimension and canonical basis of Lee homology](../lee-deformation-and-rasmussen-invariant/lee-homology-dimension-and-basis-theorem.md)).
- Prove that for every knot $K$ there is a spectral sequence of finite-dimensional bigraded $\mathbb Q$-vector spaces with $E_1^{i,j}\cong\mathrm{Kh}^{i,j}(K;\mathbb Q)$, whose differentials $d_k$, $k\ge1$, have bidegree $(1,4k)$, and with $E_\infty^{i,j}\cong\operatorname{gr}_jH^i_{\mathrm{Lee}}(K)$ ([Lee spectral sequence from Khovanov homology to Lee homology](../lee-deformation-and-rasmussen-invariant/lee-spectral-sequence.md)).
- Prove that for every knot $K$, $s_{\max}(K)=s_{\min}(K)+2$ and $s(K)=s_{\min}(K)+1=s_{\max}(K)-1$ ([Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md)).
- Prove that the ranks of $\mathrm{Kh}^{i,j}(K')\otimes\mathbb Q$ are the entries of Table 1 of the source, as computed with Bar-Natan's Fast-Kh routines available at The Knot Atlas (http://katlas.org/); in particular $\mathrm{Kh}^{0,j}(K')\otimes\mathbb Q$ is nonzero exactly for $j\in\{-1,1,3\}$, and $\mathrm{Kh}^{1,4n-1}(K')\otimes\mathbb Q=\mathrm{Kh}^{-1,1-4n}(K')\otimes\mathbb Q=0$ for every $n\ge2$ (stated without proof in Piccirillo, 2018, arXiv:1808.02923v1, Section 4, proof of Theorem 1.5 and Table 1, pp. 5–6).
- Prove that if $\mathrm{Kh}^{0,j}(K')\otimes\mathbb Q$ is nonzero exactly for $j\in\{-1,1,3\}$, then $s(K')\in\{0,2\}$ (Piccirillo, 2018, arXiv:1808.02923v1, Section 4, proof of Theorem 1.5, p. 6).
- Prove that a generator of $\mathrm{Kh}^{0,3}(K')$ survives to the last page of the Lee spectral sequence (Piccirillo, 2018, arXiv:1808.02923v1, Section 4, proof of Theorem 1.5, p. 6).

## Sources

- L. Piccirillo, *The Conway knot is not slice*, Ann. of Math. (2) 191 (2020), no. 2, 581-591, Theorem 1.1 and Sections 3-4, [doi:10.4007/annals.2020.191.2.5](https://doi.org/10.4007/annals.2020.191.2.5).
- L. Piccirillo, *The Conway knot is not slice*, arXiv:1808.02923v1 (2018), read; published as Ann. of Math. (2) 191 (2020), no. 2, 581-591.
