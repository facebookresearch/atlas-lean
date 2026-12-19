# A set as its membership predicate

A set of elements of a type $A$ is a record with one field, a predicate on $A$. Membership of $a$ means that this predicate holds at $a$. These sets form a complete atomic Boolean algebra ordered by inclusion. Binary meet and join are intersection and union, and complement negates the membership predicate. Meets and joins of arbitrary families are their intersections and unions. The atoms, that is, the minimal nonempty sets, are precisely the singletons.

## Sources

- Mathlib, [`Set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Defs.lean#L47 "Set").
- Mathlib, [`Set.instCompleteAtomicBooleanAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/BooleanAlgebra.lean#L32 "Set.instCompleteAtomicBooleanAlgebra").
- Mathlib, [`Set.isAtom_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Atoms.lean#L1116 "Set.isAtom_iff").
