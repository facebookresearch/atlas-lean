# Hairer's Reconstruction Theorem

For any regularity structure and model $Z = (\Pi, \Gamma)$, every modelled distribution $f \in \mathcal{D}^\gamma(\Gamma)$ with $\gamma > 0$ determines a unique global distribution $\mathcal{R} f \in \mathcal{S}'(\mathbb{R}^d)$ that looks locally like $\Pi_x f(x)$ up to order $\lambda^\gamma$ near every point $x$.

Let $\mathscr{T} = (A, T, G)$ be a regularity structure with $\alpha_0 := \min A$, let $r > |\alpha_0|$ be an integer, and let $Z = (\Pi, \Gamma)$ be a model on $(\mathbb{R}^d, \mathfrak{s})$. Let $\gamma > 0$.

**Theorem (Hairer's Reconstruction Theorem).** There exists a unique continuous linear operator $\mathcal{R} : \mathcal{D}^\gamma(\Gamma) \to \mathcal{C}^{\alpha_0}_{\mathrm{loc}}(\mathbb{R}^d)$ such that for every compact $K \subset \mathbb{R}^d$ (with enlarged compact $\bar{K} \supset K$), there exists $C < \infty$ such that for all $f \in \mathcal{D}^\gamma(\Gamma)$, $x \in K$, $\lambda \in (0, 1]$, and $\varphi \in \mathcal{B}_r$,

$$
\bigl|\langle \mathcal{R} f - \Pi_x f(x),\, \varphi_x^\lambda \rangle\bigr| \le C\, \|\Pi\|_{\gamma; \bar{K}}\, \|f\|_{\gamma; \bar{K}}\, \lambda^\gamma.
$$

Furthermore:

1. *(Smooth models.)* If $\Pi_x \tau$ is a continuous function for every $\tau \in T_{<\gamma}$, then $(\mathcal{R} f)(x) = (\Pi_x f(x))(x)$ pointwise.
2. *(Stability across models.)* If $Z = (\Pi, \Gamma)$ and $\bar{Z} = (\bar{\Pi}, \bar{\Gamma})$ are two models with reconstructions $\mathcal{R}, \bar{\mathcal{R}}$, and $f \in \mathcal{D}^\gamma(\Gamma)$, $\bar{f} \in \mathcal{D}^\gamma(\bar{\Gamma})$, then $\langle (\mathcal{R} f - \bar{\mathcal{R}}\bar{f}) - (\Pi_x f(x) - \bar{\Pi}_x \bar{f}(x)), \varphi_x^\lambda \rangle$ is bounded by $C\bigl(\|f; \bar{f}\|_{\gamma; \bar{K}} + \|Z; \bar{Z}\|_{\gamma; \bar{K}}\bigr)\lambda^\gamma$ locally uniformly on bounded sets of $(Z, \bar{Z}, f, \bar{f})$.

When $\gamma < 0$, a continuous reconstruction map still exists but is no longer unique (differing by distributions in $\mathcal{C}^\gamma$). The proof extends the sewing lemma across $d$-dimensional space-time via compactly supported wavelets or mollifiers.

## Depends on

- [Modelled distributions $\mathcal{D}^\gamma(\Gamma)$ and singular weighted spaces $\mathcal{D}^{\gamma, \eta}$](modelled-distributions-d-gamma.md)

## Proof depends on

- [Modelled distributions $\mathcal{D}^\gamma(\Gamma)$ and singular weighted spaces $\mathcal{D}^{\gamma, \eta}$](modelled-distributions-d-gamma.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 3, Theorem 3.10, [Springer](https://doi.org/10.1007/s00222-014-0505-4).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 13, Theorem 13.12, [Springer](https://doi.org/10.1007/978-3-030-41556-3). Locators are those of the authors' copy at https://www.hairersoft.com/hairer/notes/RoughPaths.pdf.
