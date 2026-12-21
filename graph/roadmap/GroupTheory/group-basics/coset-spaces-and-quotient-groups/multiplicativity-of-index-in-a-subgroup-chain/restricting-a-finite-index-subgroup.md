# Restricting a finite-index subgroup

Let $H$ and $K$ be subgroups of a group $G$. If $H$ has finite index in $G$, then $H\cap K$, regarded as a subgroup of $K$, has finite index in $K$. In other words, if $G$ has only finitely many left cosets of $H$, then $K$ has only finitely many left cosets of $H\cap K$.

Neither subgroup needs to be normal, and $K$ need not have finite index in $G$.

## Sources

- Mathlib, the instance [`Subgroup.instFiniteIndex_subgroupOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L817-L819), with [the subgroup of the second group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Map.lean#L282-L285) and [the finite-index condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L767-L769).
