# Product of two manifolds

Let $\mathbb{k}$ be a nontrivially normed field, $n\in\mathbb{N}\cup\{\infty,\omega\}$, $E$ and $E'$ normed vector spaces over $\mathbb{k}$, $H$ and $H'$ topological spaces, $I$ a model with corners on $E$ with model space $H$ and $I'$ a model with corners on $E'$ with model space $H'$. Let $M$ be a $C^n$ manifold with respect to $I$ (charted on $H$) and $M'$ a $C^n$ manifold with respect to $I'$ (charted on $H'$), with the same $n$.

Then $M\times M'$ is a $C^n$ manifold with respect to the product model $I\times I'$ on $E\times E'$ with model space $H\times H'$, given by $(h,h')\mapsto(I(h),I'(h'))$. Here $M\times M'$ has the product topology and the charted-space structure whose atlas consists of the products $e\times e'$ of a chart $e$ of $M$ and a chart $e'$ of $M'$, the chosen chart at $(x,x')$ being the product of the chosen charts at $x$ and $x'$.

## Sources

- Mathlib, [`IsManifold.prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L921 "IsManifold.prod").
