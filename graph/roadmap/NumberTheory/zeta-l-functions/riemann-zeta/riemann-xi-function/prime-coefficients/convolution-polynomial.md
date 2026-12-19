# Polynomial of von Mangoldt convolution powers

Let $\Lambda$ be the von Mangoldt function and $\Lambda^{*m}$ its $m$-fold
Dirichlet convolution power. For $t\in\mathbb R$ and an integer $n\ge0$, define

$$
F_t(n)=\sum_{m=1}^{\Omega(n)}t^m\Lambda^{*m}(n).
$$

Here $\Omega(n)$ counts prime factors with multiplicity. Take
$\Omega(0)=\Omega(1)=0$, so the sum is empty in either case.

## Depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md)

## Sources

- Anthropic, *formal-math*, Zeta23 (2026), [`Zeta23.XiPrime.Fmaj`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/Zeta23/XiPrime/Coeff/Basic.lean#L330-L331). Definition only; the [XiPrime checks](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/zeta23/comparator-xiprime.json#L4-L12) do not name it separately.
- Mathlib, [`ArithmeticFunction.mul_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Defs.lean#L248-L256) and [`ArithmeticFunction.cardFactors`, `cardFactors_zero` and `cardFactors_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Misc.lean#L259-L274).
