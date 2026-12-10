# Multilevel Schauder theorem for singular kernels on modelled distributions

Convolution against a singular kernel $K$ of order $\beta > 0$ lifts to an abstract operator $\mathcal{K}_\gamma : \mathcal{D}^\gamma(\Gamma) \to \mathcal{D}^{\gamma + \beta}(\Gamma)$ that intertwines with reconstruction, $\mathcal{R}(\mathcal{K}_\gamma f) = K * (\mathcal{R} f)$, generalizing classical parabolic Schauder estimates to singular SPDEs.

Let $K : \mathbb{R}^d \setminus \{0\} \to \mathbb{R}$ be a smooth compactly supported kernel that is $\beta$-regularizing ($\beta > 0$) in scaling $\mathfrak{s}$: $K = \sum_{n \ge 0} K_n$ with $\operatorname{supp} K_n \subset B_{\mathfrak{s}}(0, 2^{-n})$, $\|D^k K_n\|_{L^\infty} \lesssim 2^{n(|\mathfrak{s}| - \beta + |k|_{\mathfrak{s}})}$, and vanishing polynomial moments $\int x^k K_n(x)\,dx = 0$ for all multi-indices $|k|_{\mathfrak{s}} \le r$ with fixed integer $r > \gamma + \beta$. Let $V \subset T$ be a sector of regularity $\alpha \in A$ ($\alpha := \min\{\zeta \in A : V_\zeta \neq \{0\}\}$) equipped with an abstract integration map $\mathcal{I} : V \to T$ of order $\beta$, and let $Z = (\Pi, \Gamma)$ be an admissible model for $K$.

**Theorem (Hairer's Multilevel Schauder Estimate).** For every $\gamma > 0$ such that $\gamma + \beta \notin \mathbb{N}$ (where, for every integer $n \ge 0$, $T_n$ is spanned by the polynomials $X^k$ with $|k|_{\mathfrak{s}} = n$), there exists a continuous linear operator $\mathcal{K}_\gamma : \mathcal{D}^\gamma(V, \Gamma) \to \mathcal{D}^{\gamma + \beta}(\Gamma)$ of the form

$$
(\mathcal{K}_\gamma f)(x) = \mathcal{I} f(x) + \mathcal{J}(x) f(x) + (\mathcal{N}_\gamma f)(x)
$$

(where $\mathcal{J}(x) f(x) + (\mathcal{N}_\gamma f)(x)$ takes values in the polynomial sub-structure $\bar{T} = \mathbb{R}[X]$) such that:

1. *(Intertwining with reconstruction.)* $\mathcal{R}(\mathcal{K}_\gamma f) = K * (\mathcal{R} f)$ for every $f \in \mathcal{D}^\gamma(V, \Gamma)$;
2. *(Weighted slab estimate.)* For singular spaces $\mathcal{D}^{\gamma, \eta}(V, \Gamma)$ with $\eta < \gamma$, $\eta \wedge \alpha > -\mathfrak{s}_0$, and $(\eta \wedge \alpha) + \beta \notin \mathbb{N}$, $\mathcal{K}_\gamma$ maps $\mathcal{D}^{\gamma, \eta}$ continuously into $\mathcal{D}^{\gamma + \beta, (\eta \wedge \alpha) + \beta}$ with short-time contraction factor $T^\kappa$ ($\kappa > 0$) on $[0, T]$.

## Depends on

- [Hairer's Reconstruction Theorem](hairer-reconstruction-theorem.md)
- [Models and admissible models for a regularity structure](admissible-models-for-a-regularity-structure.md)

## Proof depends on

- [Hairer's Reconstruction Theorem](hairer-reconstruction-theorem.md)
- [Models and admissible models for a regularity structure](admissible-models-for-a-regularity-structure.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, Section 5 (Assumption 5.3 and Theorem 5.12) and Section 6 (Proposition 6.16), [Springer](https://doi.org/10.1007/s00222-014-0505-4). Locators are those of arXiv:1303.5113v4.
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), Chapter 14, Theorem 14.29, [Springer](https://doi.org/10.1007/978-3-030-41556-3). Locators are those of the authors' copy at https://www.hairersoft.com/hairer/notes/RoughPaths.pdf.
