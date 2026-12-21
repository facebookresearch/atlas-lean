# Jordan's short-cycle criteria

Let $X$ be a finite set with decidable equality and $G$ a subgroup of its symmetric group. Suppose $G$ acts transitively on $X$ and that every subset whose distinct $G$-translates are disjoint is either all of $X$ or has at most one point. If $G$ contains a transposition, meaning a permutation that exchanges two distinct points and fixes the rest, then $G$ is the full symmetric group of $X$. If $G$ instead contains a three-cycle, then it contains every even permutation of $X$.

## Idea

Conjugating a short cycle by elements of $G$ moves its support around the set. In a primitive action, no nontrivial partition into blocks can confine those copies: a transposition forces the full symmetric group, while a three-cycle forces the alternating group to lie in $G$.

Sources:

- Mathlib, [`Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Jordan.lean#L369 "Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem").
- Mathlib, [`Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Jordan.lean#L407 "Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem").

## Statements

- [A primitive subgroup containing a transposition](transposition-criterion.md)
- [A primitive subgroup containing a three-cycle](three-cycle-criterion.md)
