# The Hom bundle has Cⁿ transition maps

Let $k$ be a nontrivially normed field and $B$ a charted space with a model with corners on a normed $k$-space. Let $V,W\to B$ be topological vector bundles with normed model fibres $F,G$. In each fibre of $W$, addition, negation and scalar multiplication are continuous. Fix $n\in\mathbb N\cup\{\infty,\omega\}$, where $C^\infty$ means smooth and $C^\omega$ analytic.

For each pair of trivializations in the atlas of $V$, assume that the change of fibre coordinates, viewed as a function of the base point with values in the continuous linear operators on $F$, is $C^n$ on the overlap. Make the same assumption for $W$ with model fibre $G$. At each point of an overlap this tests continuity and $C^n$ regularity in the preferred extended base chart, relative to the range of the base model; the operator space uses its ordinary linear coordinates.

Write $\mathcal L_k(A,D)$ for the space of continuous $k$-linear maps from $A$ to $D$.

The bundle over $B$ with fibre $\mathcal L_k(V_x,W_x)$ at $x$ and model fibre $\mathcal L_k(F,G)$ also has $C^n$ changes of trivialization.

Source: Mathlib, [`ContMDiffVectorBundle.continuousLinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Hom.lean#L126 "ContMDiffVectorBundle.continuousLinearMap").
