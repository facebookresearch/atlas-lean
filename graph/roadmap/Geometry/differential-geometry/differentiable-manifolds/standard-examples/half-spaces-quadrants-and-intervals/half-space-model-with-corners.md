# The half-space model with corners

Let $n\ge1$, and let $\mathbb{H}^n=\{x\in\mathbb{R}^n:x_0\ge0\}$ be the Euclidean half-space. The half-space model with corners is the model with corners over $\mathbb{R}$, with vector space $\mathbb{R}^n$ (the Euclidean space) and model space $\mathbb{H}^n$, defined as follows.

- Its map $\mathbb{H}^n\to\mathbb{R}^n$ is the inclusion. It is defined on all of $\mathbb{H}^n$, and its target is $\{x\in\mathbb{R}^n:x_0\ge0\}$.
- Its inverse sends $x\in\mathbb{R}^n$ to the point obtained by replacing $x_0$ with $\max(x_0,0)$ and keeping the other coordinates.

## Sources

- Mathlib, [`modelWithCornersEuclideanHalfSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Real.lean#L200 "modelWithCornersEuclideanHalfSpace").
