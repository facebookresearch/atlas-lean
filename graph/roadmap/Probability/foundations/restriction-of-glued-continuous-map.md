# Restriction recovers the pieces of a glued continuous map

Let $X$ and $Y$ be topological spaces. Let $(S_i)_{i\in I}$ be subsets of $X$ such that each $x\in X$ has
some $S_i$ as a neighborhood. Suppose the continuous maps $f_i:S_i\to Y$ agree on all overlaps:
$f_i(x)=f_j(x)$ whenever $x\in S_i\cap S_j$. Let $f:X\to Y$ be the continuous map obtained by gluing these
maps, using at each $x$ the value from a piece containing $x$. Then for every $i\in I$,

$$
f|_{S_i}=f_i.
$$

## Sources

- [Mathlib, `ContinuousMap.liftCover_restrict` and `ContinuousMap.liftCover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Basic.lean#L369-L393).
