# Categories of compact Hausdorff spaces

For a property $P$ of topological spaces, an object of the category of compact Hausdorff spaces with property $P$ is a topological space that is compact, Hausdorff and satisfies $P$; morphisms are continuous maps. Taking $P$ always true gives the category of compact Hausdorff spaces.

## Idea

One definition serves compact Hausdorff, profinite, light profinite and Stonean spaces at once, so a construction such as a binary product or a finite coproduct is made once, for every property $P$ that the construction preserves.

## Statements

- [Compact Hausdorff spaces with a property (`CompHausLike`)](compact-hausdorff-spaces-with-a-property.md)
- [The category of compact Hausdorff spaces (`CompHaus`)](the-category-of-compact-hausdorff-spaces.md): Specializes the main definition to the property that always holds.

## In Mathlib

- [When the product of two objects again has the property, the product space with its projections is their product in the category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHausLike/Cartesian.lean#L48 "CompHausLike.productIsLimit")
- [The disjoint union of finitely many objects, when it has the property, is their coproduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHausLike/Limits.lean#L62 "CompHausLike.finiteCoproduct")
- [The terminal compact Hausdorff space is the one-point space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHaus/Limits.lean#L38 "CompHaus.terminalIsoPUnit")
- [A presheaf preserving finite products sends a finite disjoint union to the product of its values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHausLike/SigmaComparison.lean#L67 "CompHausLike.isIsoSigmaComparison")
- [Compacta: sets with a limit for every ultrafilter, the algebras for the ultrafilter monad, which describe compact Hausdorff spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Compactum.lean#L80 "Compactum")
