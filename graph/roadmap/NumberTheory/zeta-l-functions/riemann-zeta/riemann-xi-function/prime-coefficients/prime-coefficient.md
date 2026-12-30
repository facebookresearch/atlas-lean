# Prime coefficient at a complex parameter

For $B\in\mathbb C$ and an integer $n\ge0$, define

$$
C(n;B)=-\Lambda(n)+\sum_{0\le j<\Omega(n)}(B^{-1})^{j+1}D_j(n).
$$

Here $\Lambda$ is the von Mangoldt function and $D_j$ is the Dirichlet
convolution of $m\mapsto\Lambda(m)\log m$ with the $j$-th Dirichlet power of
$\Lambda$. Count prime factors with multiplicity in $\Omega(n)$, taking
$\Omega(0)=\Omega(1)=0$ (empty sums). Use $0^{-1}=0$.

## Depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)
- [Log-weighted von Mangoldt convolutions](log-weighted-convolution.md)

## Sources

- Anthropic, *formal-math*, Zeta23 (2026), [`Zeta23.XiPrime.xiCoeff`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Defs.lean#L74-L82). Definition only; the [XiPrime checks](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L12) do not name it separately.
- Mathlib, [`ArithmeticFunction.cardFactors`, `cardFactors_zero` and `cardFactors_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L259-L274).
