# Parameter derivative of a fixed-interval integral

Let $H,E$ be real normed spaces, $x_0\in H$, and $U$ a neighbourhood of $x_0$. Let $a,b\in\mathbb R$ and let $\mu$ be a locally finite measure on $\mathbb R$. Suppose $f:H\times\mathbb R\to E$ is jointly $C^1$ on $U\times[\min(a,b),\max(a,b)]$. Then the map

$$
F(x)=\int_a^b f(x,t)\,d\mu(t)
$$

has Fréchet derivative at $x_0$ given by the integral of continuous linear maps

$$
DF(x_0)=\int_a^b D_x f(x_0,t)\,d\mu(t).
$$

The partial derivative on the right holds $t$ fixed. Only $U$ being a neighbourhood is needed: $U$ itself need not be open. Both integrals use $(a,b]$ in increasing order and a minus sign when reversing the order. They are Bochner integrals, defined to be zero in an incomplete target or for a nonintegrable integrand.

## Sources

- [Mathlib, `intervalIntegral.hasFDerivAt_integral_of_contDiffOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ParametricIntervalIntegral.lean#L142-L155); [interval convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L662-L665) and [Bochner integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L157-L160).
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435), for the application to primitives.
