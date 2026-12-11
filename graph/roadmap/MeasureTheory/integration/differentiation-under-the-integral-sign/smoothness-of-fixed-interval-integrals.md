# Smoothness of fixed-interval integrals

Let $H,E$ be real normed spaces, $\mu$ a locally finite measure on the real line, $a,b\in\mathbb R$, and $U\subseteq H$ open. Write $J=[\min(a,b),\max(a,b)]$. If $f:H\times\mathbb R\to E$ is jointly $C^n$ on $U\times J$, then

$$
x\longmapsto \int_a^b f(x,t)\,d\mu(t)
$$

is $C^n$ on $U$. The order $n$ may be any nonnegative integer or $\infty$. In particular, the case $n=0$ gives continuity. The endpoints do not move with $x$.

The interval integral is oriented: when $a\le b$ it integrates over $(a,b]$, and interchanging the endpoints changes its sign. The *regularity* hypothesis uses the closed interval $J$. The integral uses the Bochner convention of returning zero for an incomplete target or a nonintegrable integrand; completeness is not an additional hypothesis of this formulation.

## Sources

- [Mathlib, `ContDiffOn.parametric_intervalIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ParametricIntervalIntegral.lean#L161-L174); [interval convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L662-L665) and [Bochner integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L157-L160).
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435), for the application to primitives.
