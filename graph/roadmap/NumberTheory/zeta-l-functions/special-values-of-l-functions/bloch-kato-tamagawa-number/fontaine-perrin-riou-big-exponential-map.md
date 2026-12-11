# Fontaine–Perrin-Riou big exponential map

For a crystalline representation $V$ of $G_{\mathbb{Q}_p}$, Perrin-Riou's big exponential map interpolates the Bloch–Kato exponential maps $\exp_{V(k)}$ and dual exponential maps $\exp^*_{V(k)}$ across all cyclotomic twists $k \in \mathbb{Z}$ as a single morphism of Iwasawa modules.

**Theorem (Perrin-Riou, 1994; Colmez, 1998; Berger, 2003, Theorem II.13).** Let $p$ be an odd prime, let $\mathbb{Q}_{p,\infty} = \mathbb{Q}_p(\mu_{p^\infty})$ with $\Gamma = \operatorname{Gal}(\mathbb{Q}_{p,\infty}/\mathbb{Q}_p) \cong \mathbb{Z}_p^\times$, let $\Lambda = \mathbb{Z}_p[[\Gamma]]$ be the Iwasawa algebra, and let $\mathcal{H}(\Gamma)$ be the ring of locally analytic distributions of moderate growth on $\Gamma$ (with differential operator $\partial = (1 + T)\frac{d}{dT}$ in the power-series coordinate $T$ of the Amice transform). Let $V$ be a crystalline $\mathbb{Q}_p$-representation of $G_{\mathbb{Q}_p}$ whose Hodge–Tate weights lie in $[a, b]$ (with $\mathbb{Q}_p(1)$ having Hodge–Tate weight $+1$, so $\operatorname{Fil}^{-h} D_{\mathrm{cris}}(V) = D_{\mathrm{cris}}(V)$ whenever $h \ge b$), and choose an integer $h \ge \max(1, b)$. Denote by $e_k$ the canonical basis of $\mathbb{Q}_p(k)$, by $t \in B_{\mathrm{cris}}^+$ Fontaine's period, and by $\mathrm{pr}_{V(k)} \colon H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V) \to H^1(\mathbb{Q}_p, V(k))$ the projection to the $k$-th cyclotomic twist. Then there exists a canonical $\mathcal{H}(\Gamma)$-linear homomorphism

$$
\Omega_{V, h} \colon \bigl(\mathcal{H}(\Gamma) \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V)\bigr)^{\Delta = 0} \longrightarrow \mathcal{H}(\Gamma) \otimes_{\Lambda} H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V) / H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V)_{\mathrm{tors}}
$$

(where $H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V) = \bigl(\varprojlim_n H^1(\mathbb{Q}_p(\mu_{p^n}), T)\bigr) \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$) such that for every $f \in (\mathcal{H}(\Gamma) \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V))^{\Delta = 0}$ and every integer $k \in \mathbb{Z}$ for which $1 - \varphi$ is invertible on $D_{\mathrm{cris}}(V(k))$:

1. (**Exponential interpolation**, for $k \ge 1 - h$)

$$
\mathrm{pr}_{V(k)}\bigl(\Omega_{V, h}(f)\bigr) = (h + k - 1)!\,\exp_{V(k)}\!\left((1 - p^{-1}\varphi^{-1})(1 - \varphi)^{-1}\bigl(\partial^{-k} f\bigr)(0) \otimes t^{-k} e_k\right);
$$

2. (**Dual-exponential interpolation / explicit reciprocity law**, Colmez 1998, Berger 2003, for $k \le -h$)

$$
\exp^*_{V(k)}\!\Bigl(\mathrm{pr}_{V(k)}\bigl(\Omega_{V, h}(f)\bigr)\Bigr) = \frac{(-1)^{h + k - 1}}{(-h - k)!}\,(1 - p^{-1}\varphi^{-1})(1 - \varphi)^{-1}\bigl(\partial^{-k} f\bigr)(0) \otimes t^{-k} e_k.
$$

## Expansion

This is an umbrella theorem of $p$-adic Iwasawa theory. A formalizable expansion needs:

- Coleman power series and $(\varphi, \Gamma)$-module descriptions of $H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V)$ (Herr complex, Cherbonnier–Colmez);
- Berger's reconstruction of $\Omega_{V, h}$ via $p$-adic differential equations and $N_{\mathrm{rig}}(V)$;
- the explicit reciprocity law (Colmez 1998, Berger 2003, Kato–Kurihara–Tsuji) proving the interpolation identities for both $\exp_{V(k)}$ and $\exp^*_{V(k)}$.

## Depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato dual exponential map](bloch-kato-dual-exponential-map.md)
- [Crystalline representations](../../../algebraic-number-theory/galois-representations/p-adic-hodge-theory/crystalline-representations.md)
- [(φ, Γ)-modules and p-adic differential equations](../../../algebraic-number-theory/galois-representations/p-adic-hodge-theory/phi-gamma-modules-and-p-adic-differential-equations.md)

## Proof depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato dual exponential map](bloch-kato-dual-exponential-map.md)
- [(φ, Γ)-modules and p-adic differential equations](../../../algebraic-number-theory/galois-representations/p-adic-hodge-theory/phi-gamma-modules-and-p-adic-differential-equations.md)

## Sources

- Bernadette Perrin-Riou, *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*, Inventiones Mathematicae 115 (1994), no. 1, 81–149, §3.2, <https://doi.org/10.1007/BF01231755>.
- Pierre Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Annals of Mathematics (2) 148 (1998), no. 2, 485–571, <https://doi.org/10.2307/120976>.
- Laurent Berger, *Bloch and Kato's exponential map: three explicit formulas*, Documenta Mathematica, Extra Volume: Kazuya Kato's Fiftieth Birthday (2003), 99–129, Theorem II.13, <https://www.elibm.org/article/10011510>.
