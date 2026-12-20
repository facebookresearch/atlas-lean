# Sets and their Boolean algebra

A set of elements of a type $A$ is a record with one field, a predicate on $A$. Membership of $a$ means that this predicate holds at $a$.

## Idea

Every nonempty set contains a singleton. A singleton has no nonempty proper subset, so the minimal nonempty sets are exactly the singletons.

## Statements

- [A set as its membership predicate (`Set`)](a-set-as-its-membership-predicate.md).

## In Mathlib

- [Sets are equivalent to their membership predicates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean#L74 "Set.memEquiv").
- [The complete atomic Boolean algebra on the subsets of a type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/BooleanAlgebra.lean#L32 "Set.instCompleteAtomicBooleanAlgebra").
- [Membership in the complement is negated membership](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L112 "Set.mem_compl_iff").
- [The atoms of the inclusion order are exactly the singletons](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Atoms.lean#L1116 "Set.isAtom_iff").
