# Exponentiating a sum of real logarithms

Let $(b_i)_{i\in I}$ be a family of strictly positive real numbers and let $s\in\mathbb R$.
If the sums $\sum_{i\in F}\log b_i$ tend to $s$ as the finite subsets $F$ of $I$ increase
under inclusion, then the products $\prod_{i\in F} b_i$ tend to $\exp(s)$ along the same
finite subsets. For $I=\varnothing$ the sum is zero and the product is one.

## Sources

- Mathlib, [`Real.hasProd_of_hasSum_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Summable.lean#L60-L62 "Real.hasProd_of_hasSum_log").
