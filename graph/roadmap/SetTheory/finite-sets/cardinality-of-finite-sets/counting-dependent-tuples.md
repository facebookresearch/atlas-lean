# Counting finite dependent tuples

Let $I$ be a finite index type with decidable equality. For each $i\in I$ let $A_i$ be a finite type. The number of tuples choosing one element of $A_i$ for every $i$ is

$$
\left|\prod_{i\in I} A_i\right|=\prod_{i\in I}|A_i|.
$$

## Sources

- Mathlib, [`Fintype.card_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L135-L136), with [`Fintype.card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean#L39-L40).
