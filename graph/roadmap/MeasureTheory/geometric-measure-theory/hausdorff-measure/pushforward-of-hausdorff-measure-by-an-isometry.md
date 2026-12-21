# Pushforward of Hausdorff measure by an isometry

Let $X$ and $Y$ be extended metric spaces with their Borel $\sigma$-algebras. Let $f:X\to Y$ preserve distances, including infinite distances. For $d\in\mathbb R$, write $H_X^d$ and $H_Y^d$ for [Hausdorff measure](d-dimensional-hausdorff-measure/hausdorff-measure.md) in the diameter convention. Empty covering sets have cost zero. For a nonempty set of diameter $r$ the cost is $r^d$, with $0^0=\infty^0=1$ and, for $d<0$, $0^d=\infty$ and $\infty^d=0$.

If $d\ge 0$ or $f$ is surjective, the pushforward of $H_X^d$ by $f$ is the restriction of $H_Y^d$ to the range of $f$:

$$
f_* H_X^d = H_Y^d\big|_{f(X)}.
$$

This is an equality of measures on $Y$. On a Borel set $B\subseteq Y$ the two sides are $H_X^d(f^{-1}(B))$ and $H_Y^d(B\cap f(X))$, respectively. No measurability assumption on $f(X)$ is required.

## Sources

- Mathlib, [`Isometry.map_hausdorffMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L834-L838 "Isometry.map_hausdorffMeasure").
