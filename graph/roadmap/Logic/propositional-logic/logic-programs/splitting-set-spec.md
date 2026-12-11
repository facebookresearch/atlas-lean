# Splitting Set Spec

A splitting-set predicate together with its defining equivalence: a set `U` of atoms splits a
finite ground normal program `P` exactly when every rule `r ∈ P` with `r.head ∈ U` has all its
positive body atoms `r.pos` and all its negated body atoms `r.neg` in `U`.
