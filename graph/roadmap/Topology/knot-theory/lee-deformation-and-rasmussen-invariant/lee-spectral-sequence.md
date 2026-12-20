# Lee spectral sequence from Khovanov homology to Lee homology

The bounded quantum filtration on Lee's complex $C_{\mathrm{Lee}}(D)$ induces a convergent spectral sequence whose first page is rational Khovanov homology $\operatorname{Kh}^{i,j}(L; \mathbb{Q})$, whose higher differentials raise quantum degree by multiples of $4$, and whose $E_\infty$-page is the associated graded space of $H_{\mathrm{Lee}}(L)$.

**Theorem (Lee 2005, Theorem 4.2; Rasmussen 2010, Section 2.3).** For every oriented link diagram $D$ of a link $L$, the descending filtration $F^p C_{\mathrm{Lee}}^i(D)$ is finite and exhaustive, yielding a spectral sequence $\{(E_k^{i,j}(D), d_k)\}_{k \ge 1}$ of finite-dimensional bigraded $\mathbb{Q}$-vector spaces with the following properties:

1. **Re-indexed pages (steps of $4$):** Because $C_{\mathrm{Lee}}(D)$ splits as a direct sum of subcomplexes by the residue class of $j \pmod 4$ and $d_{\mathrm{Lee}} = d_{\mathrm{Kh}} + \Phi$ raises $j$ only by $0$ and $+4$, re-indexing the filtration in steps of $4$ (setting $\widetilde{F}^m C_{\mathrm{Lee}}^i(D) = F^{4m + \varepsilon} C_{\mathrm{Lee}}^i(D)$ on each residue summand $j \equiv \varepsilon \pmod 4$) gives an $E_0$-page $(C^{i,j}(D; \mathbb{Q}), d_{\mathrm{Kh}})$ and an $E_1$-page equal to rational Khovanov homology:

$$
E_1^{i,j}(D) \cong \operatorname{Kh}^{i,j}(L; \mathbb{Q}),
$$

with first higher differential $d_1 = [\Phi] : E_1^{i,j} \to E_1^{i+1, j+4}$ (under unscaled $j$-indexing, $d_r = 0$ whenever $4 \nmid r$ and $d_4 = [\Phi]$).
2. **Bidegrees and link invariance:** On the re-indexed pages, each differential $d_k$ ($k \ge 1$) has bidegree $(+1, 4k)$ in the $(i, j)$ grading, and every page $E_k^{i,j}(D)$ for $k \ge 1$ is an ambient-isotopy invariant of $L$.
3. **Finite convergence:** Since $C_{\mathrm{Lee}}(D)$ is finite-dimensional, there exists $N$ such that $E_k = E_\infty$ for all $k \ge N$, and

$$
E_\infty^{i,j}(L) \cong \operatorname{gr}_j H_{\mathrm{Lee}}^i(L) = F^j H_{\mathrm{Lee}}^i(L) / F^{j+1} H_{\mathrm{Lee}}^i(L).
$$

## Depends on

- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [D₁ class Of](../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-chain-complexes/d-class-of.md)

## Proof depends on

- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [D₁ class Of](../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-chain-complexes/d-class-of.md)

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 4.2, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.3 and Section 2.4, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
