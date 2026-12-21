# The von Mangoldt function

The von Mangoldt function $\Lambda:\mathbb N\to\mathbb R$ assigns $\log p$ to $p^k$ for a prime $p$ and a positive integer $k$, and assigns zero to every other natural number. Here $\log$ is the natural logarithm. In particular $\Lambda(0)=\Lambda(1)=0$.

## Idea

The weight depends on the prime, not its exponent: $\Lambda(2)=\Lambda(4)=\Lambda(8)=\log 2$, whereas $\Lambda(6)=0$. In the sum of $\Lambda(d)$ over the positive divisors of $12$, the nonzero terms come from $2$, $4$ and $3$. They contribute $2\log 2+\log 3=\log 12$, illustrating how prime powers account for multiplicities without putting an exponent in the definition.

## Statements

- [Von Mangoldt function](von-mangoldt-function.md) — [`ArithmeticFunction.vonMangoldt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean#L65 "ArithmeticFunction.vonMangoldt").

## In Mathlib

- [`ArithmeticFunction.vonMangoldt_apply_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean#L89 "ArithmeticFunction.vonMangoldt_apply_prime") — on a prime the weight is its logarithm.
- [`ArithmeticFunction.vonMangoldt_apply_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean#L86 "ArithmeticFunction.vonMangoldt_apply_pow") — raising an argument to a positive power does not change its weight.
