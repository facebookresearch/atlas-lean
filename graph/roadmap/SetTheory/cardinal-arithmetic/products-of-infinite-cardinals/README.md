# Products of infinite cardinals

If $a$ and $b$ are cardinals both at least $\aleph_0$, then $a b=\max(a,b)$.

## Idea

The key step is that the square of every infinite cardinal $\kappa$ has size $\kappa$. Well-order a set of that size by its initial ordinal and order pairs by their larger coordinate first, breaking ties lexicographically. The predecessors of each pair fit inside the square of a smaller set, which allows induction on cardinals. For unequal infinite factors the product lies between $\max(a,b)$ and its square.

## Statements

- [Multiplying two infinite sizes (`Cardinal.mul_eq_max`)](multiplying-two-infinite-sizes.md).
