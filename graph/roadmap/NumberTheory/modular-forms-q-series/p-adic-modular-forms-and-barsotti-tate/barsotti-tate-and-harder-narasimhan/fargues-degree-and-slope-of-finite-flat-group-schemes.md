# Fargues's degree and slope of a finite flat group scheme

For a commutative finite locally free group scheme $G$ of $p$-power order over the valuation ring $\mathcal{O}_K$ of a $p$-adic field $K$, Fargues's degree $\deg(G) \in \mathbb{R}_{\ge 0}$ measures the length of its conormal module along the identity section, defining the slope $\mu(G) = \deg(G)/\operatorname{ht}(G) \in \mathbb{R}_{\ge 0}$.

**Definition (Fargues's degree, height, and slope).** Let $K$ be a complete non-archimedean field of mixed characteristic $(0, p)$ (for instance a finite extension of $\mathbb{Q}_p$ or $\mathbb{C}_p$) with valuation ring $\mathcal{O}_K$ and valuation $v_p \colon K^\times \to \mathbb{R}$ normalized by $v_p(p) = 1$. Let $G \to \operatorname{Spec}\mathcal{O}_K$ be a commutative finite locally free group scheme of $p$-power order $\operatorname{rk}(G) = p^h$ ($h \ge 0$) with identity section $e \colon \operatorname{Spec}\mathcal{O}_K \to G$.

1. The **height** of $G$ is the non-negative integer $\operatorname{ht}(G) := h = \log_p \operatorname{rk}(G)$.
2. The conormal module $\omega_G := e^*\Omega^1_{G/\mathcal{O}_K}$ is a finitely presented torsion $\mathcal{O}_K$-module (hence isomorphic to $\bigoplus_{i=1}^r \mathcal{O}_K / a_i \mathcal{O}_K$ for nonzero $a_i \in \mathcal{O}_K$). The **degree** of $G$ is

$$
\deg(G) := \sum_{i=1}^r v_p(a_i) \in \mathbb{R}_{\ge 0}.
$$

3. When $G \ne 0$ (so $\operatorname{ht}(G) > 0$), the **slope** of $G$ is the ratio

$$
\mu(G) := \frac{\deg(G)}{\operatorname{ht}(G)} \in \mathbb{R}_{\ge 0}.
$$

## Remarks

The source's claims beyond the statement above. The degree satisfies $0 \le \deg(G) \le \operatorname{ht}(G)$ (hence $\mu(G) \in [0, 1]$), is additive on exact sequences $0 \to G' \to G \to G'' \to 0$ of finite flat group schemes over $\mathcal{O}_K$, vanishes if and only if $G$ is étale, equals $\operatorname{ht}(G)$ if and only if $G$ is multiplicative, satisfies $\deg(G^D) = \operatorname{ht}(G) - \deg(G)$ and $\mu(G^D) = 1 - \mu(G)$ under Cartier duality, and satisfies $\deg(G_1) \le \deg(G_2)$ for any generic-fiber isomorphism $u \colon G_1 \to G_2$ with equality if and only if $u$ is an isomorphism over $\mathcal{O}_K$ (Fargues 2010, §4, Proposition 4 and Corollaire 4).

## Depends on

- [Connected–étale exact sequence for finite flat group schemes](connected-etale-exact-sequence.md)
- [Finite locally free group schemes and Cartier duality](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)

## Proof depends on

- [Connected–étale exact sequence for finite flat group schemes](connected-etale-exact-sequence.md)
- [Finite locally free group schemes and Cartier duality](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)

## Sources

- Laurent Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*, Journal für die reine und angewandte Mathematik 645 (2010), 1–39, §4, Proposition 4 and Corollaire 4, <https://doi.org/10.1515/CRELLE.2010.058>.
