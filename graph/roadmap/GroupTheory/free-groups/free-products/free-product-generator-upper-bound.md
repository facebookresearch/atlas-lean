# Upper bound on the number of generators of a free product

Let $A$ and $B$ be [finitely generated groups](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md). Write $r(G)$ for the [least size of a generating set](rank-of-a-finitely-generated-group.md) of a finitely generated group $G$. The [free product](free-product.md) $A\ast B$ has a finite [generating set](../../group-basics/generated-subgroup.md) $S$ with

$$
|S|\le r(A)+r(B).
$$

Either or both factors may be trivial, with rank zero.

## Sources

- The upper bound is one direction of the [Grushko–Neumann rank formula](grushko-neumann-rank-formula.md).
- For the rank convention only: Mathlib, [`Group.rank_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Rank.lean#L40 "Group.rank_spec") and [`Group.rank_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Rank.lean#L49 "Group.rank_eq_zero").
