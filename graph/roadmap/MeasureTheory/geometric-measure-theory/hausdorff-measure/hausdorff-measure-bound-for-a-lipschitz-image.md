# Hausdorff measure bound for a Lipschitz image

Let $X$ and $Y$ be extended metric spaces with their Borel σ-algebras. Let $A\subseteq X$, let $f:X\to Y$, and let $K$ be a finite nonnegative real number. Suppose that $f$ is $K$-Lipschitz on $A$: for all $x,x'\in A$ the extended distances satisfy

$$
d_Y(f(x),f(x'))\le K\,d_X(x,x').
$$

For every real $d\ge 0$, write $\mu_H^d$ for the unnormalized [Hausdorff measure](d-dimensional-hausdorff-measure/hausdorff-measure.md) of dimension $d$ in the respective spaces. Then

$$
\mu_H^d(f(A))\le K^d\,\mu_H^d(A).
$$

Neither $A$ nor $f(A)$ is required to be measurable. The bound includes the empty set. Products and powers use $[0,\infty]$ arithmetic, with $0\cdot\infty=0$ and $K^0=1$ even for $K=0$.

## Sources

- Mathlib, [`LipschitzOnWith.hausdorffMeasure_image_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L733-L735), with the space assumptions at lines 122 and 680 and [the unnormalized measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L535-L550).
- Mathlib, [`LipschitzOnWith`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Lipschitz.lean#L63-L64) and [`ENNReal.rpow_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean#L497).
