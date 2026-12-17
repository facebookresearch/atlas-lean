# Johnson's cohomological characterization of amenability

A discrete group $\Gamma$ is amenable if and only if $H^1_b(\Gamma, E') = 0$ for every dual normed $\mathbb{R}[\Gamma]$-module $E'$, equivalently $H^n_b(\Gamma, E') = 0$ for every $n \ge 1$ and every dual module $E'$.

**Theorem (Johnson, 1972).** For a discrete group $\Gamma$, the following conditions are equivalent:

1. $\Gamma$ is amenable (admits a left-invariant mean on $\ell^\infty(\Gamma, \mathbb{R})$);
2. $H^n_b(\Gamma, E') = 0$ for every integer $n \ge 1$ and every dual normed $\mathbb{R}[\Gamma]$-module $E'$;
3. $H^1_b(\Gamma, E') = 0$ for every dual normed $\mathbb{R}[\Gamma]$-module $E'$;
4. $H^1_b(\Gamma, E_0') = 0$ for $E_0 = \ell^\infty(\Gamma, \mathbb{R}) / \mathbb{R} \cdot \mathbf{1}$ with the left translation action.

**Proof outline.** $(1) \Rightarrow (2)$ is the vanishing theorem for amenable groups via invariant means, and $(2) \Rightarrow (3) \Rightarrow (4)$ are immediate. For $(4) \Rightarrow (1)$, set $E = \ell^\infty(\Gamma, \mathbb{R}) / \mathbb{R} \cdot \mathbf{1}$, so $E'$ identifies isometrically with the subspace of functionals $\varphi \in \ell^\infty(\Gamma, \mathbb{R})'$ satisfying $\varphi(\mathbf{1}) = 0$. Let $\delta_g \in \ell^\infty(\Gamma, \mathbb{R})'$ be point evaluation at $g \in \Gamma$, and define the bounded $\Gamma$-invariant homogeneous $1$-cocycle $J \in Z^1_b(\Gamma, E')^\Gamma$ by $J(g_0, g_1) = \delta_{g_1} - \delta_{g_0}$ (which vanishes on $\mathbf{1}$ and has $\|J\|_\infty \le 2$). By $(4)$, $J = \delta^0 \alpha$ for some $\alpha \in C^0_b(\Gamma, E')^\Gamma$, meaning $\alpha(g) = g \cdot \varphi_0$ for a single $\varphi_0 \in E'$ with $g \cdot \varphi_0 - \varphi_0 = \delta_g - \delta_1$. Then $\mu = \delta_1 - \varphi_0 \in \ell^\infty(\Gamma, \mathbb{R})'$ satisfies $\mu(\mathbf{1}) = 1$ and $g \cdot \mu = \mu$ for all $g \in \Gamma$. Taking the Jordan decomposition $\mu = \mu_+ - \mu_-$ (or normalizing the positive part $|\mu|$ via the Riesz lattice structure of $\ell^\infty(\Gamma)'$) yields a $\Gamma$-invariant positive normalized functional, i.e., a left-invariant mean on $\Gamma$.

## Depends on

- [Normed and dual group modules](normed-and-dual-group-modules.md)
- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Proof depends on

- [Vanishing of bounded cohomology for amenable groups](vanishing-of-bounded-cohomology-for-amenable-groups.md)
- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 3, Lemma 3.2, Theorem 3.6, Theorem 3.10, and Corollary 3.11.
- Barry E. Johnson, *Cohomology in Banach Algebras*, Memoirs of the American Mathematical Society, no. 127, AMS (1972), [DOI 10.1090/memo/0127](https://doi.org/10.1090/memo/0127).
