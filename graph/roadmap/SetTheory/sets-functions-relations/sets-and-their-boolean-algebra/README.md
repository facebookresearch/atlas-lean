# Sets and their Boolean algebra

A set of elements of a type $A$ is a record with one field, a predicate on $A$. Membership of $a$ means that this predicate holds at $a$. These sets form a complete atomic Boolean algebra ordered by inclusion. Binary meet and join are intersection and union, and complement negates the membership predicate. Meets and joins of arbitrary families are their intersections and unions. The atoms, that is, the minimal nonempty sets, are precisely the singletons.

## Idea

Pick an element of a nonempty set. Its singleton sits below the set in the inclusion order, and removing that element leaves the empty set. This explains why singletons are the smallest nonempty pieces.

## Statements

- [A set as its membership predicate (`Set`)](a-set-as-its-membership-predicate.md).

## In Mathlib

- [Sets are equivalent to their membership predicates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L74 "Set.memEquiv").
- [The complete atomic Boolean algebra on the subsets of a type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/BooleanAlgebra.lean#L32 "Set.instCompleteAtomicBooleanAlgebra").
- [Membership in the complement is negated membership](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L112 "Set.mem_compl_iff").
