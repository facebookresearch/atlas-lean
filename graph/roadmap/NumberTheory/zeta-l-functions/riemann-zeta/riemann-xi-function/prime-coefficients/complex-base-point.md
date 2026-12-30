# Complex base point at height $T$

For real $T$, the base point for the xi-derivative prime coefficients is

$$
B_T=\frac{\ell_T}{2}+\frac{i\pi}{4},\qquad
\ell_T=\log\left(\frac{T}{2\pi}\right),
$$

where $i$ is the imaginary unit. Here the real logarithm at a nonzero argument
means the natural logarithm of its absolute value, and $\log 0=0$.

## Sources

- Anthropic, *formal-math*, Zeta23 (2026), [`Zeta23.l`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/Defs.lean#L48-L49) and [`Zeta23.XiPrime.LT`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Defs.lean#L84-L85). Definitions only; the [XiPrime checks](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L12) do not name them separately.
- Mathlib, [`Real.log_zero` and `Real.log_abs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L102-L114).
