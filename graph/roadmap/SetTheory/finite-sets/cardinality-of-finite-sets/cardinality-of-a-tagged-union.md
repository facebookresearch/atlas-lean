# Cardinality of a finite tagged union

Let $I$ be a finite index type and let $A_i$ be a finite type for each $i\in I$. In the disjoint union each element retains its index, so its elements are pairs $(i,a)$ with $i\in I$ and $a\in A_i$. Its cardinality is

$$
\left|\coprod_{i\in I} A_i\right|=\sum_{i\in I}|A_i|.
$$

## Sources

- Mathlib, [`Fintype.card_sigma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L163-L164), with [`Fintype.card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean#L39-L40).
