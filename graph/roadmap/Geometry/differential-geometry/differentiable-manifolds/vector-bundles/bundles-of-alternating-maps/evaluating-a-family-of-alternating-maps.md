# Evaluating a Cⁿ family of alternating maps

Let $k$ be a nontrivially normed field and $B$ a charted space with a model with corners on a normed $k$-space. Let $V,W\to B$ be topological vector bundles with normed model fibres $F,G$. In each fibre of $W$, addition, negation and scalar multiplication are continuous. Let $M$ be another charted space with a model with corners on a normed $k$-space. Fix $n\in\mathbb N\cup\{\infty,\omega\}$, where $C^\infty$ means smooth and $C^\omega$ analytic, and a map $b:M\to B$.

Let $J$ be a finite index set, possibly empty. At each $m\in M$ take a continuous alternating $J$-multilinear map $A_m:(V_{b(m)})^J\to W_{b(m)}$ and, for each $j\in J$, a vector $v_{j,m}\in V_{b(m)}$. Suppose $m\mapsto(b(m),A_m)$ is $C^n$ into the total space of the alternating-map bundle, and each $m\mapsto(b(m),v_{j,m})$ is $C^n$ into the total space of $V$. Then $m\mapsto(b(m),A_m((v_{j,m})_{j\in J}))$ is $C^n$ into the total space of $W$.

Here $C^n$ means that the map is continuous at each point and its coordinate expression is $C^n$ there within the range of the source model. Use the preferred extended charts at the point and its image. For a bundle total space the preferred chart uses the chosen bundle trivialization and the chosen chart of the base at the image's base point.

Source: Mathlib, [`ContMDiff.continuousAlternatingMap_bundle_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/ContinuousAlternatingMap.lean#L404 "ContMDiff.continuousAlternatingMap_bundle_apply").
