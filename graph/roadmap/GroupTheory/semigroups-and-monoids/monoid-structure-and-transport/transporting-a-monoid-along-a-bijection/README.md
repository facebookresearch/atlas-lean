# Transporting a monoid along a bijection

Let $e:X\to Y$ be a bijection with specified inverse, and let $Y$ be a monoid. The transported monoid on $X$ has identity $e^{-1}(1_Y)$ and product $x\cdot y=e^{-1}(e(x)e(y))$. Its natural powers are $x^n=e^{-1}(e(x)^n)$ for every $n\in\mathbb N$.

## Idea

In the transported coordinates the bijection is multiplicative by construction: one can compute a product on the familiar carrier and pull the answer back instead of choosing an unrelated operation.

Sources:

- [Mathlib, `Equiv.monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/TransferInstance.lean#L159 "Equiv.monoid").
- [Mathlib, `Equiv.mulEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/TransferInstance.lean#L100 "Equiv.mulEquiv").

## Statements

- [A monoid structure pulled back through a bijection](a-monoid-structure-pulled-back-through-a-bijecti.md)
- [Transporting an absorbing element with the monoid](transporting-an-absorbing-element-with-the-monoi.md) — When the target also has an absorbing zero, the same transport recovers it as well as the monoid operations.
