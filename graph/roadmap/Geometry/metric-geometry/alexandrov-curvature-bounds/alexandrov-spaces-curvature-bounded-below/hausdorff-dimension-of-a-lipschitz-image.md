# Hausdorff dimension of a Lipschitz image

Let $X,Y$ be extended metric spaces, $S\subseteq X$ and $f:X\to Y$. Suppose that for some nonnegative real $K$ and all $x,y\in S$,

$$
d_Y(f(x),f(y))\le K d_X(x,y).
$$

Then $\dim_H f(S)\le\dim_H S$, where $\dim_H$ denotes Hausdorff dimension.

## Sources

- [Mathlib, Hausdorff dimension under a map Lipschitz on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L339-L341).
