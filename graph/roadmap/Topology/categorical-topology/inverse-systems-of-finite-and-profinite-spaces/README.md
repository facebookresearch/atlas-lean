# Inverse systems of finite and profinite spaces

For a profinite space $X$, consider the diagram indexed by the discrete quotients of $X$, its partitions into finitely many clopen sets, sending each one to the corresponding finite discrete quotient space. The quotient maps from $X$ form a cone over this diagram with apex $X$, and this cone is a limit cone.

## Idea

A profinite space is determined by its finite discrete quotients. Locally constant functions on a cofiltered limit come from one stage of the system.

## Statements

- [A profinite space as the limit of its finite quotients (`Profinite.lim`)](a-profinite-space-as-the-limit-of-its-finite-quo.md)

## In Mathlib

- [On a cofiltered limit of profinite spaces, every locally constant function factors through some stage](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Profinite/CofilteredLimit.lean#L185 "Profinite.exists_locallyConstant")
- [For a limit cone over a cofiltered diagram of finite sets, viewed as profinite spaces, whose projections are surjective, the comparison functor from the index category is initial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Profinite/Extend.lean#L88 "Profinite.Extend.functor_initial")
- [A compact subset of a product of totally disconnected Hausdorff spaces is the limit of its projections to finite partial products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Profinite/Product.lean#L152 "Profinite.indexCone_isLimit")
