# Normed and dual group modules

A normed $\mathbb{R}[\Gamma]$-module is a real normed vector space equipped with a linear isometric action of a group $\Gamma$; a dual normed $\mathbb{R}[\Gamma]$-module is the topological dual of a normed $\mathbb{R}[\Gamma]$-module with the contragredient action.

**Definition.** Let $\Gamma$ be a discrete group.

1. A **normed $\mathbb{R}[\Gamma]$-module** is a real normed vector space $(V, \|\cdot\|_V)$ equipped with a left linear action $\Gamma \times V \to V$, $(g, v) \mapsto g \cdot v$, by linear isometries: $\|g \cdot v\|_V = \|v\|_V$ for all $g \in \Gamma$ and $v \in V$. It is a **Banach $\Gamma$-module** if $(V, \|\cdot\|_V)$ is complete.
2. A **bounded $\Gamma$-morphism** $\alpha \colon V \to W$ between normed $\mathbb{R}[\Gamma]$-modules is a $\Gamma$-equivariant bounded linear operator, with operator norm $\|\alpha\| = \sup_{\|v\|_V \le 1} \|\alpha(v)\|_W < \infty$.
3. Given a normed $\mathbb{R}[\Gamma]$-module $E$, its topological dual $E' = \mathrm{Hom}_{\mathrm{cont}}(E, \mathbb{R})$ with the dual norm and contragredient action

    $$
    (g \cdot \varphi)(e) = \varphi(g^{-1} \cdot e) \qquad (g \in \Gamma,\; \varphi \in E',\; e \in E)
    $$

    is the **dual normed $\mathbb{R}[\Gamma]$-module** of $E$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

None.

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 1, Section 1.4 and Chapter 3, Section 3.3.
