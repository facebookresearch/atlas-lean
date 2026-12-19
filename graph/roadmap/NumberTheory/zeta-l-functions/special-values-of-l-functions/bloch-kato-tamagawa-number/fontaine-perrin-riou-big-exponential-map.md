# Fontaine–Perrin-Riou big exponential map

For a crystalline representation $V$ of $G_{\mathbb{Q}_p}$, Perrin-Riou's big exponential map interpolates the Bloch–Kato exponential maps $\exp_{V(k)}$ and dual exponential maps $\exp^*_{V(k)}$ across all cyclotomic twists $k \in \mathbb{Z}$ as a single morphism of Iwasawa modules.

**Theorem (Perrin-Riou, 1994; Colmez, 1998; Berger, 2003, Theorems II.10 and II.13).** Let $p$ be an odd prime, let $\mathbb{Q}_{p,\infty} = \mathbb{Q}_p(\mu_{p^\infty})$ with $\Gamma = \operatorname{Gal}(\mathbb{Q}_{p,\infty}/\mathbb{Q}_p) \cong \mathbb{Z}_p^\times$ and $H_{\mathbb{Q}_p} = \operatorname{Gal}(\overline{\mathbb{Q}}_p / \mathbb{Q}_{p,\infty})$, let $\Lambda = \mathbb{Z}_p[[\Gamma]]$, and let $\mathcal{H}(\Gamma)$ be the ring of locally analytic distributions of moderate growth on $\Gamma$. Identify $\mathcal{H}(\Gamma)$ with $(\mathcal{B}_{\mathrm{rig},\mathbb{Q}_p}^+)^{\psi = 0}$ via the Mellin transform $g(\gamma - 1) \mapsto g(\gamma - 1)(1 + \pi)$ (with differential operator $\partial = (1 + \pi)\frac{d}{d\pi}$). Let $V$ be a crystalline $\mathbb{Q}_p$-representation of $G_{\mathbb{Q}_p}$, choose a $G_{\mathbb{Q}_p}$-stable $\mathbb{Z}_p$-lattice $T \subset V$ (setting $H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V) := (\varprojlim_n H^1(\mathbb{Q}_p(\mu_{p^n}), T)) \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$, independent of $T$, with $\Lambda$-torsion submodule $V^{H_{\mathbb{Q}_p}}$), and choose an integer $h \ge 1$ such that $\operatorname{Fil}^{-h} D_{\mathrm{cris}}(V) = D_{\mathrm{cris}}(V)$. Define $\Delta(f)$ for $f \in (\mathcal{B}_{\mathrm{rig},\mathbb{Q}_p}^+)^{\psi = 0} \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V) \cong \mathcal{H}(\Gamma) \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V)$ as the image of $\bigoplus_{j=0}^{h} (\partial^j f)(0)$ in $\bigoplus_{j=0}^{h} (D_{\mathrm{cris}}(V)/(1 - p^j \varphi_V)D_{\mathrm{cris}}(V))(j)$ (Berger 2003, p. 120). Denote by $e_k$ the canonical basis of $\mathbb{Q}_p(k)$, by $t \in B_{\mathrm{cris}}^+$ Fontaine's period, and by $\varphi_{V(k)}$ the Frobenius on $D_{\mathrm{cris}}(V(k)) = D_{\mathrm{cris}}(V) \otimes_{\mathbb{Q}_p} \mathbb{Q}_p t^{-k} e_k$ (satisfying $\varphi_{V(k)}(x \otimes t^{-k} e_k) = p^{-k} \varphi_V(x) \otimes t^{-k} e_k$). Then there exists a canonical $\mathcal{H}(\Gamma)$-linear homomorphism (Berger 2003, Definition II.12 and Theorem II.13, pp. 120–121)

$$
\Omega_{V, h} \colon \bigl(\mathcal{H}(\Gamma) \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V)\bigr)^{\Delta = 0} \longrightarrow \mathcal{H}(\Gamma) \otimes_{\Lambda} H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V) / V^{H_{\mathbb{Q}_p}}
$$

(landing in $\mathcal{D}_{\mathrm{rig}}^+(V)^{\psi = 1} / V^{H_{\mathbb{Q}_p}}$ via Fontaine's isomorphism $\mathcal{D}(V)^{\psi = 1} \xrightarrow{\sim} H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V)$ of Berger Theorem II.8) such that for every $f \in (\mathcal{H}(\Gamma) \otimes_{\mathbb{Q}_p} D_{\mathrm{cris}}(V))^{\Delta = 0}$ and every integer $k \in \mathbb{Z}$ for which $1 - \varphi_{V(k)}$ is invertible on $D_{\mathrm{cris}}(V(k))$ (which forces $V(k)^{G_{\mathbb{Q}_p}} = 0$) — where $\mathrm{pr}_{\mathbb{Q}_p, V(k)} \colon H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V(k)) \to H^1(\mathbb{Q}_p, V(k))$ is the level-$0$ Iwasawa projection, extended on $\mathcal{D}(V(k))^{\psi = 1} \xrightarrow{\sim} H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V(k))$ to $h^1_{\mathbb{Q}_p, V(k)} \colon \mathcal{D}_{\mathrm{rig}}^{\dagger}(V(k))^{\psi = 1} \to H^1(\mathbb{Q}_p, V(k))$ (Berger §I.4, Proposition I.8 and Lemma I.9, pp. 108–111) and then restricted to the submodule $\mathcal{D}_{\mathrm{rig}}^+(V(k))^{\psi = 1} \subset \mathcal{D}_{\mathrm{rig}}^{\dagger}(V(k))^{\psi = 1}$ receiving $\Omega_{V, h}(f) \otimes e_k$ (vanishing on $V(k)^{H_{\mathbb{Q}_p}}$ under this hypothesis and therefore descending to the quotient) — the following identities hold in Berger's sign convention (Theorem II.10 at level $0$, p. 119; see Remark II.17 for Perrin-Riou's sign convention):

1. (**Exponential interpolation**, for $h + k \ge 1$)

    $$
    h^1_{\mathbb{Q}_p, V(k)}\bigl(\Omega_{V, h}(f) \otimes e_k\bigr) = (-1)^{h + k - 1}\,(h + k - 1)!\,\exp_{\mathbb{Q}_p, V(k)}\!\left((1 - p^{-1}\varphi_{V(k)}^{-1})(1 - \varphi_{V(k)})^{-1}\bigl((\partial^{-k} f)(0) \otimes t^{-k} e_k\bigr)\right);
    $$

2. (**Dual-exponential interpolation**, Colmez 1998, Berger 2003, Theorem II.10, for $h + k \le 0$, with $\exp^*_{V(k)}$ denoted $\exp^*_{\mathbb{Q}_p, V^*(1-k)}$ in Berger 2003)

    $$
    \exp^*_{V(k)}\!\Bigl(h^1_{\mathbb{Q}_p, V(k)}\bigl(\Omega_{V, h}(f) \otimes e_k\bigr)\Bigr) = \frac{1}{(-h - k)!}\,(1 - p^{-1}\varphi_{V(k)}^{-1})(1 - \varphi_{V(k)})^{-1}\Bigl((\partial^{-k} f)(0) \otimes t^{-k} e_k\Bigr).
    $$

## Expansion

This is an umbrella theorem of $p$-adic Iwasawa theory. A formalizable expansion needs:

- Coleman power series and $(\varphi, \Gamma)$-module descriptions of $H^1_{\mathrm{Iw}}(\mathbb{Q}_p, V)$ (Herr complex, Cherbonnier–Colmez);
- Berger's reconstruction of $\Omega_{V, h}$ via $p$-adic differential equations and $N_{\mathrm{rig}}(V)$;
- derivation of Perrin-Riou's explicit reciprocity pairing formula (Colmez 1998; Berger 2003, §II.6, Theorem II.16, pp. 122–123) from the interpolation identities for $\exp_{V(k)}$ and $\exp^*_{V(k)}$ (Theorems II.10 and II.13).

## Depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato dual exponential map](bloch-kato-dual-exponential-map.md)
- [Crystalline representations](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/crystalline-representations.md)
- [(φ, Γ)-modules and p-adic differential equations](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/phi-gamma-modules-and-p-adic-differential-equations.md)

## Proof depends on

- [Bloch–Kato exponential map](bloch-kato-exponential-map.md)
- [Bloch–Kato dual exponential map](bloch-kato-dual-exponential-map.md)
- [(φ, Γ)-modules and p-adic differential equations](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/phi-gamma-modules-and-p-adic-differential-equations.md)

## Sources

- Bernadette Perrin-Riou, *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*, Inventiones Mathematicae 115 (1994), no. 1, 81–149, §2.2 and §3.2, <https://doi.org/10.1007/BF01231755>.
- Pierre Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Annals of Mathematics (2) 148 (1998), no. 2, 485–571, <https://doi.org/10.2307/121003>.
- Laurent Berger, *Bloch and Kato's exponential map: three explicit formulas*, Documenta Mathematica, Extra Volume: Kazuya Kato's Fiftieth Birthday (2003), 99–129, §I.4 (Proposition I.8 and Lemma I.9, pp. 108–111), Theorems II.8, II.10, II.13, II.16, Definition II.12, and Remark II.17 (pp. 118–124), <https://doi.org/10.4171/dms/3/3>.
