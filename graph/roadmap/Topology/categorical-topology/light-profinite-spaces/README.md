# Light profinite spaces

The category of light profinite spaces is the category of compact Hausdorff spaces that are totally disconnected and second countable, with continuous maps as morphisms.

## Idea

Light profinite spaces are the limits of sequences of finite discrete spaces, indexed by the natural numbers. They are the test spaces of light condensed mathematics.

## Statements

- [Light profinite spaces (`LightProfinite`)](light-profinite-spaces.md)

## In Mathlib

- [A light profinite space as a cone, with the space itself as apex, over its sequence of finite quotients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/AsLimit.lean#L64 "LightProfinite.asLimitCone")
- [Finite products give light profinite spaces a cartesian monoidal structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Cartesian.lean#L26 "LightProfinite.instCartesianMonoidalCategory")
- [For a limit cone over a sequence of finite sets, viewed as light profinite spaces, whose projections are surjective, the comparison functor from the index category is initial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Extend.lean#L76 "LightProfinite.Extend.functor_initial")
- [The one-point space is terminal among light profinite spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Limits.lean#L40 "LightProfinite.isTerminalPUnit")
- [The one-point compactification of the natural numbers as a light profinite space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Sequence.lean#L53 "LightProfinite.NatUnionInfty")
- [Every nonempty light profinite space is an injective object among profinite spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Injective.lean#L140 "Profinite.injective_of_light")
