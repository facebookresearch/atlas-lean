# Model category structures

A model category is a category with finite limits and colimits and three specified classes of morphisms: weak equivalences, fibrations and cofibrations. All three are closed under retracts; for composable maps, if two of the maps and their composite are weak equivalences, so is the third. Every map factors as a cofibration followed by a fibration with either chosen factor a weak equivalence. Every commutative square with a cofibration on the left and a fibration on the right has a diagonal filler if either of those two maps is a weak equivalence.

## Idea

Factor a map from the initial object to a given object as a cofibration followed by a trivial fibration. The intermediate object is cofibrant and maps to the original object by a weak equivalence. This illustrates why the axioms ask for a choice of which factor is trivial.

## Statements

- [Lifting and factorization for three map classes (`HomotopicalAlgebra.ModelCategory`)](lifting-and-factorization-for-three-map-classes.md)
- [Cofibrations lift against trivial fibrations](cofibration-trivial-fibration-lifting.md) (`HomotopicalAlgebra.ModelCategory.cm4b`)
