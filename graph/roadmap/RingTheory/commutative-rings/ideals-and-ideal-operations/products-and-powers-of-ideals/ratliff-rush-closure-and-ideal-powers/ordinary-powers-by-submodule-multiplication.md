# Ordinary powers by submodule multiplication

Let $R$ and $A$ be semirings with identity. Suppose $A$ is a left $R$-module with $(r\cdot a)b=r\cdot(ab)$ for $r\in R$ and $a,b\in A$. For an $R$-submodule $M$ of $A$, define the sequence $P_n$ for $n\geq 0$ by

$$
P_0=R\cdot 1_A,\qquad P_{n+1}=P_n M.
$$

Here the product consists of finite sums of products in the indicated order. Then $M^n=P_n$ for every nonnegative integer $n$.

## Sources

- Mathlib, [`Submodule.pow_eq_npowRec`, `Submodule.pow_zero` and `Submodule.pow_succ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Operations.lean#L320-L324), for the recursion.
- Mathlib, [`Submodule.one_eq_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Operations.lean#L81-L85) and [`Submodule.mul` and `Submodule.mul_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Operations.lean#L213-L223), for the initial submodule and the product.
