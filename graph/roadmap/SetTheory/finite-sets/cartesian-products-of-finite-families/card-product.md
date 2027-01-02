# Cardinality of the Cartesian product of two finite sets

Let $s$ be a finite set of elements of a type $\alpha$ and let $t$ be a finite set of elements of a type $\beta$. Their Cartesian product $s \times t = \{(a, b) \in \alpha \times \beta : a \in s,\ b \in t\}$ has cardinality

$$
|s \times t| = |s| \cdot |t|.
$$

This includes the empty cases, where $|s \times t| = 0$ if either $s$ or $t$ is empty.

## Sources

- Mathlib, [`Finset.card_product`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Prod.lean#L141 "Finset.card_product").
