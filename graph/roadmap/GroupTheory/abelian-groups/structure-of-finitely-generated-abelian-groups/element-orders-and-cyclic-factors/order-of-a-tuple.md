# The order of a tuple in a finite product

Let $I$ be a finite index set and $M_i$ a monoid for each $i\in I$. For $x\in\prod_{i\in I}M_i$, let $o$ denote element order, with value zero for infinite order. Then

$$
o(x)=\operatorname{lcm}_{i\in I} o(x_i),
$$

where the least common multiple of an empty family is $1$.

## Sources

Source: Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://judsonbooks.org/aata-files/aata-20260811.pdf), edition dated 4 August 2026, §9.2.1, Corollary 9.2.6, p. 124, for tuples of finite-order elements of groups.

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Pi.orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1424 "Pi.orderOf").
