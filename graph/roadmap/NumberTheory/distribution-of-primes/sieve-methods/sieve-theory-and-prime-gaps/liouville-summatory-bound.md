# Prime number theorem for the Liouville function with logarithmic savings

For real $y\ge 1$ write $L(y)=\sum_{1\le m\le y}\lambda(m)$, where the sum is
over integers, $\lambda(m)=(-1)^{\Omega(m)}$ and $\Omega(m)$ counts prime
factors with multiplicity, with $\Omega(1)=0$. For every real $A>0$
there is a constant $C_A>0$ such that for every real $y\ge 2$,

$$
|L(y)|\le C_A\,\frac{y}{(\log y)^A}.
$$

Here and below $\log$ denotes the natural logarithm.

## Depends on

None.

## Proof depends on

- [Prime number theorem with error term for Chebyshev's theta](../../prime-number-theorem/error-term-in-the-prime-number-theorem/prime-number-theorem-chebyshev-theta-err.md)
- [Bound for the difference of the two Chebyshev functions](../../prime-number-theorem/psi-sub-theta-le-sqrt-add-cbrt.md)
- [El Marraki's bound for the Mertens function with every logarithmic power](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/mertens-function-and-explicit-bounds/mertens-all-powers-of-el-marraki-pnt.md)
- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Expansion

- Quantitative prime number theorem required for the Mertens bound.
- Square-divisor identity for the Liouville function.
- Bound for the contribution of large square divisors.

## Sources

The bound is derived here from the linked results. For the definition only:
[Mathlib, `ArithmeticFunction.liouville`, lines 28–36](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Liouville.lean#L28-L36).
