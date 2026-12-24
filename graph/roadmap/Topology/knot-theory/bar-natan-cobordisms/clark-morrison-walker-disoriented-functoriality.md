# Sign-corrected strict functoriality of Khovanov homology

Disoriented seam-decorated cobordisms (Clark-Morrison-Walker over $\mathbb{Z}[i]$) and oriented $\mathfrak{gl}_2$-foams or sign-corrected movie maps (Blanchet, Vogel, and Sano over $\mathbb{Z}$) resolve every movie-move sign, yielding strictly functorial Khovanov homology on smooth link cobordisms.

**Theorem (Clark-Morrison-Walker 2009, Theorem 1.1; Caprau 2008; Blanchet 2010, Theorem 1.4; Vogel 2020; Sano 2021).**

1. **Disoriented cobordisms over $\mathbb{Z}[i]$ (Clark-Morrison-Walker 2009; Caprau 2008):** Replacing $\mathcal{C}\mathrm{ob}^3_{\bullet/l}$ with disoriented $1$-manifolds and seam-decorated cobordisms with Gaussian-integer coefficients $\mathbb{Z}[i]$ (or any ring containing a square root of $-1$) defines a bigraded link homology naturally isomorphic to $\operatorname{Kh}^{i,j}(L; \mathbb{Z}[i])$ on which every smooth oriented link cobordism $\Sigma : L_0 \to L_1$ in $\mathbb{R}^3 \times [0, 1]$ induces a strictly well-defined homomorphism of bidegree $(0, \chi(\Sigma))$ invariant under all fifteen Carter-Saito movie moves with exact sign $+1$.
2. **Integral strict functoriality over $\mathbb{Z}$ (Blanchet 2010; Vogel 2020; Sano 2021):** Using oriented $\mathfrak{gl}_2$-foams (Blanchet) or sign-corrected Reidemeister and Morse movie morphisms in the classical setting (Vogel; Sano), every smooth oriented link cobordism $\Sigma : L_0 \to L_1$ in $\mathbb{R}^3 \times [0, 1]$ induces a strictly well-defined integral homomorphism $\Phi_\Sigma : \operatorname{Kh}^{i,j}(L_0; \mathbb{Z}) \to \operatorname{Kh}^{i, j + \chi(\Sigma)}(L_1; \mathbb{Z})$ with $\Phi_{\Sigma_2 \circ \Sigma_1} = \Phi_{\Sigma_2} \circ \Phi_{\Sigma_1}$ and $\Phi_{L \times [0,1]} = +\mathrm{id}$.

## Depends on

- [Sign discrepancy in standard untwisted Khovanov movie assignments](sign-discrepancy-in-untwisted-khovanov-functoriality.md)
- [Movie representations and the Carter-Saito movie-move theorem](movie-representation-and-carter-saito-movie-moves.md)

## Proof depends on

- [Functoriality of Khovanov homology up to sign (Jacobsson and Bar-Natan)](jacobsson-bar-natan-functoriality-up-to-sign.md)
- [Movie representations and the Carter-Saito movie-move theorem](movie-representation-and-carter-saito-movie-moves.md)
- [Ring maps from a quadratic ring](../../../NumberTheory/algebraic-number-theory/quadratic-fields/faithfulness-of-real-evaluation-in-a-quadratic-r/ring-maps-from-a-quadratic-ring.md)

## Expansion

Expand along the integral route (Blanchet 2010 / Sano 2021) or the $\mathbb{Z}[i]$ disoriented route (Clark-Morrison-Walker 2009): (1) define disoriented planar $1$-manifolds and seam-decorated cobordisms over $\mathbb{Z}[i]$, or oriented $\mathfrak{gl}_2$-foams with thickness-$1$ and thickness-$2$ facets over $\mathbb{Z}$ (or Sano's signed classical Reidemeister/Morse morphisms); (2) formulate the modified local sphere, dot, seam/foam, and neck-cutting relations; (3) verify exact $+1$ invariance for all 15 oriented Carter-Saito movie moves (including MM6, MM8, and MM10); and (4) establish the canonical isomorphism to $\operatorname{Kh}^{i,j}(L; R)$ over $R = \mathbb{Z}[i]$ or $R = \mathbb{Z}$.

## Sources

- D. Clark, S. Morrison, and K. Walker, *Fixing the functoriality of Khovanov homology*, Geom. Topol. 13 (2009), no. 3, 1499-1582, Theorem 1.1, [doi:10.2140/gt.2009.13.1499](https://doi.org/10.2140/gt.2009.13.1499).
- C. Caprau, *sl(2) tangle homology with a parameter and singular cobordisms*, Algebr. Geom. Topol. 8 (2008), no. 2, 729-756, [doi:10.2140/agt.2008.8.729](https://doi.org/10.2140/agt.2008.8.729).
- C. Blanchet, *An oriented model for Khovanov homology*, J. Knot Theory Ramifications 19 (2010), no. 2, 291-312, Theorem 1.4, [doi:10.1142/S0218216510007863](https://doi.org/10.1142/S0218216510007863).
- P. Vogel, *Functoriality of Khovanov homology*, J. Knot Theory Ramifications 29 (2020), no. 4, 2050020, [doi:10.1142/S0218216520500200](https://doi.org/10.1142/S0218216520500200).
- T. Sano, *Fixing the functoriality of Khovanov homology: a simple approach*, J. Knot Theory Ramifications 30 (2021), no. 11, 2150074, [doi:10.1142/S0218216521500747](https://doi.org/10.1142/S0218216521500747).
