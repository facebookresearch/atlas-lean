# Divisor formula for the sum of element orders of a cyclic group

Let $C_n$ be a cyclic group of order $n$, where $n$ is a positive integer. Its [sum of element orders](sum-of-element-orders.md) is

$$
\psi(C_n)=\sum_{d\mid n}d\,\varphi(d),
$$

where the sum ranges over the positive divisors of $n$ and $\varphi$ is [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md). For $n=1$, this is $1=1\cdot\varphi(1)$.

By [Lagrange's theorem](../../group-basics/lagrange-theorem.md), every element order divides $n$. For each positive divisor $d$ of $n$, [exactly $\varphi(d)$ elements have order $d$](../counts-of-elements-of-each-order/cyclic-order-count.md).

## Sources

- The order-counting identity is Mathlib's [`IsCyclic.card_orderOf_eq_totient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L155 "IsCyclic.card_orderOf_eq_totient"). Summing this count weighted by the element order gives the displayed divisor formula.
