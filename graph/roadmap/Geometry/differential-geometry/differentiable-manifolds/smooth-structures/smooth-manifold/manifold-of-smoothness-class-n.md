# Manifold of smoothness class n

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $n\in\mathbb{N}\cup\{\infty,\omega\}$ be a smoothness exponent ($\omega$ meaning analytic), and let $M$ be a topological space with a charted-space structure modelled on $H$ (an atlas of open partial homeomorphisms from $M$ to $H$, and for each point a chosen chart of the atlas whose domain contains it).

Then $M$ is a $C^n$ manifold with respect to $I$ when, for any two charts $e,e'$ of the atlas, the coordinate change $\tau=e'\circ e^{-1}$, an open partial homeomorphism of $H$ from $e(U\cap U')$ to $e'(U\cap U')$ where $U,U'$ are the domains of $e,e'$, satisfies: $I\circ\tau\circ I^{-1}$ is $C^n$ on the set of $y\in I(H)$ with $I^{-1}(y)\in e(U\cap U')$, and $I\circ\tau^{-1}\circ I^{-1}$ is $C^n$ on the set of $y\in I(H)$ with $I^{-1}(y)\in e'(U\cap U')$, $C^n$ on a set meaning $C^n$ over $\mathbb{k}$ in the sense of derivatives within that set. In other words, every coordinate change lies in the groupoid of $C^n$ coordinate changes of $H$ defined by $I$. No Hausdorff, second-countability or finite-dimensionality assumption is part of the definition.

## Sources

- Mathlib, [`IsManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L777 "IsManifold").
