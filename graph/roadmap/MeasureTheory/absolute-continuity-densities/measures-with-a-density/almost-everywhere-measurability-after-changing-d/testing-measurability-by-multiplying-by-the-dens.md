# Testing measurability by multiplying by the density

Let $\mu$ be a measure on $X$, let $f$ be a measurable function on $X$ with finite nonnegative real values, and let $g$ map $X$ into a real normed space equipped with its Borel sigma-algebra. The function $g$ is almost everywhere measurable for the measure with density $f$ relative to $\mu$ if and only if $x\mapsto f(x)g(x)$, using real scalar multiplication, is almost everywhere measurable for $\mu$. If $f$ is identically zero, the changed measure and the scaled function are both zero. No nonvanishing or integrability hypothesis on $f$ is imposed.

Source: Mathlib, [`aemeasurable_withDensity_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/LebesgueNormedSpace.lean#L22 "aemeasurable_withDensity_iff").
