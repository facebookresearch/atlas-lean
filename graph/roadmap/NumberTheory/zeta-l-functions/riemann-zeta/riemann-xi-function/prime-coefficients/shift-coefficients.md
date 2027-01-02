# Coefficients of the shift at the xi base point

For real $T$ take the complex base point $B_T=\tfrac12\log(T/(2\pi))+i\pi/4$,
using the real logarithm of the absolute value off zero and $\log 0=0$.
For integers $r,n\ge0$ define

$$
e_r(T,n)=\sum_{0\le j<\Omega(n)}
(-1)^r\binom{r+j}{j}(B_T^{-1})^{j+1+r}D_j(n).
$$

Here $D_j$ is the convolution of the log-weighted von Mangoldt function with
the $j$-th Dirichlet power of the von Mangoldt function. The count $\Omega(n)$
includes repeated prime factors; at $n=0,1$ the count is zero and the sum is
empty. The definition includes degree zero.

## Depends on

- [Complex base point at height $T$](complex-base-point.md)
- [Log-weighted von Mangoldt convolutions](log-weighted-convolution.md)

## Sources

- Anthropic, *formal-math*, Zeta23 (2026), [`Zeta23.XiPrime.eGen`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/ReexpansionGen.lean#L71-L74) and its specialization [`Zeta23.XiPrime.eXi`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Reexpansion.lean#L25-L26). Definitions only; the [XiPrime checks](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L12) do not name them separately.
- Mathlib, [`ArithmeticFunction.cardFactors`, `cardFactors_zero` and `cardFactors_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L259-L274).
