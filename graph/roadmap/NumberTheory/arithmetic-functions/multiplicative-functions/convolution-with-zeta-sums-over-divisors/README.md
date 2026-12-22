# Convolution with zeta sums over divisors

Let $R$ be a semiring and let $f:\mathbb N\to R$ and satisfy $f(0)=0$. Let $u(0)=0$ and $u(n)=1$ for positive $n$. Their Dirichlet convolution (multiplication of arithmetic functions by summing over ordered factor pairs), evaluated at any natural $n$, is the sum of $f(d)$ over positive divisors of $n$, taking the divisor set of zero to be empty.

## Idea

For positive $n$, choosing the second factor $d$ in a factor pair determines the first as $n/d$. The first factor contributes only the weight one.

## Statements

- [Dirichlet convolution turns the constant-one kernel into divisor summation](dirichlet-convolution-turns-the-constant-one-ker.md) — `ArithmeticFunction.coe_zeta_mul_apply`.

## In Mathlib

- [`ArithmeticFunction.mul_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Defs.lean#L254 "ArithmeticFunction.mul_apply") — dirichlet convolution as a sum over factor pairs.
