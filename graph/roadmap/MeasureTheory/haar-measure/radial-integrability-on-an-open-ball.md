# Radial integrability on an open ball

Let $E$ be a nonzero finite-dimensional real normed space of dimension $d$, with its Borel $\sigma$-algebra and an additive Haar measure $\mu$. Let $F$ be a real normed space, $f:\mathbb R\to F$ a function and $R\in\mathbb R$.

The map $x\mapsto f(\|x\|)$ is integrable for $\mu$ on $\{x\in E:\|x\|<R\}$ if and only if the map $r\mapsto r^{d-1}f(r)$ is Lebesgue integrable on $(0,R)$. The power acts by real scalar multiplication. For $R\le 0$ both integration sets are empty.

Here integrability means almost everywhere strong measurability and a finite integral of the norm for the restricted measure. No separate measurability hypothesis on $f$ is imposed.

## Sources

- Mathlib, [`MeasureTheory.integrableOn_fun_norm_addHaar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L274-L295) (equivalence, with ambient hypotheses at [lines 253–254](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L253-L254)).
- Mathlib, [`MeasureTheory.IntegrableOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L94-L95), [`MeasureTheory.Integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L57-L59) and [`MeasureTheory.HasFiniteIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/HasFiniteIntegral.lean#L92-L94) (integrability conventions).
