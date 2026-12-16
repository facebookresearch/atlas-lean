# Maximal atlas of a manifold

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $n\in\mathbb{N}\cup\{\infty,\omega\}$ a smoothness exponent ($\omega$ meaning analytic), and let $M$ be a topological space with a charted-space structure modelled on $H$ (an atlas of open partial homeomorphisms from $M$ to $H$, and for each point a chosen chart of the atlas whose domain contains it).

The maximal $C^n$ atlas of $M$ for $I$ is the set of open partial homeomorphisms $e$ from $M$ to $H$ such that, for every chart $e'$ of the atlas of $M$, both coordinate changes $e'\circ e^{-1}$ and $e\circ e'^{-1}$ belong to the groupoid of $C^n$ coordinate changes of $H$ defined by $I$. The definition does not assume that $M$ is a $C^n$ manifold.

## Sources

- Mathlib, [`IsManifold.maximalAtlas`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L868 "IsManifold.maximalAtlas").
