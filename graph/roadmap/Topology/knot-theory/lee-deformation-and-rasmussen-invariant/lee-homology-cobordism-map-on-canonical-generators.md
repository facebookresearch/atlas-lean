# Cobordism-induced maps on Lee homology and canonical generators

A smooth link cobordism $\Sigma : L_0 \to L_1$ induces a filtered map $\Phi_\Sigma : H_{\mathrm{Lee}}(L_0) \to H_{\mathrm{Lee}}(L_1)$ of filtered degree at least $\chi(\Sigma)$ (up to sign), and when $\Sigma$ is a connected oriented cobordism between knots $K_0$ and $K_1$, $\Phi_\Sigma$ is an isomorphism taking canonical generators to nonzero rational multiples of canonical generators.

**Theorem (Rasmussen 2010, Section 4.2 and Section 4.3).** Let $\Sigma \subset \mathbb{R}^3 \times [0, 1]$ be a smooth oriented link cobordism from $L_0$ to $L_1$.

1. **Filtered functoriality:** The cobordism induces a $\mathbb{Q}$-linear map $\Phi_\Sigma : H_{\mathrm{Lee}}(L_0) \to H_{\mathrm{Lee}}(L_1)$ (well-defined up to an overall sign $\pm 1$) that is filtered of degree $\chi(\Sigma)$, meaning

$$
\Phi_\Sigma\bigl(F^p H_{\mathrm{Lee}}(L_0)\bigr) \subseteq F^{p + \chi(\Sigma)} H_{\mathrm{Lee}}(L_1) \qquad (p \in \mathbb{Z}).
$$

2. **Action on canonical generators:** If every connected component of $\Sigma$ has nonempty boundary in $L_0$, then for every orientation $o_0$ of $L_0$,

$$
\Phi_\Sigma([\mathfrak{s}_{o_0}]) = \sum_{o_1} c_{o_0, o_1} [\mathfrak{s}_{o_1}],
$$

where the sum runs over orientations $o_1$ of $L_1$ that extend together with $o_0$ to an orientation of $\Sigma$, and every coefficient $c_{o_0, o_1} \in \mathbb{Q}^\times$ is nonzero.
3. **Connected knot cobordisms:** In particular, if $K_0$ and $K_1$ are knots and $\Sigma : K_0 \to K_1$ is a connected oriented cobordism, then $\Phi_\Sigma : H_{\mathrm{Lee}}^0(K_0) \to H_{\mathrm{Lee}}^0(K_1)$ is an isomorphism sending $[\mathfrak{s}_{o_0}]$ to a nonzero multiple of $[\mathfrak{s}_{o_1}]$ and $[\mathfrak{s}_{\bar{o}_0}]$ to a nonzero multiple of $[\mathfrak{s}_{\bar{o}_1}]$.

## Depends on

- [Smooth link cobordisms and elementary Morse pieces](../bar-natan-cobordisms/smooth-link-cobordism.md)
- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)

## Proof depends on

- [Functoriality of Khovanov homology up to sign (Jacobsson and Bar-Natan)](../bar-natan-cobordisms/jacobsson-bar-natan-functoriality-up-to-sign.md)
- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)

## Expansion

Decompose into: (1) verifying filtered invariance up to sign of the movie maps on $C_{\mathrm{Lee}}$ from Bar-Natan's universal cobordism functoriality specialized at $(h, t) = (0, 1)$; (2) explicit computation of the elementary birth, death, and saddle maps in the diagonal $(a, b)$ basis of $A_{\mathrm{Lee}}$ (where $m_{\mathrm{Lee}}(a \otimes a) = 2a$, $m_{\mathrm{Lee}}(b \otimes b) = -2b$, $\Delta_{\mathrm{Lee}}(a) = a \otimes a$, $\Delta_{\mathrm{Lee}}(b) = b \otimes b$); (3) tracking the action of Reidemeister equivalences on canonical generators $[\mathfrak{s}_o]$ (each scales $[\mathfrak{s}_o]$ by a nonzero rational factor); and (4) induction over a movie decomposition for connected cobordisms (weakly connected components).

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 4.2 and Section 4.3, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
