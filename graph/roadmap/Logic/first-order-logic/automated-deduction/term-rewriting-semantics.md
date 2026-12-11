# Term Rewriting Semantics

For a language `L` and variable type `V`, this structure gives a predicate on sets of term pairs
and a step relation for each set. A set is legal exactly when each left side is not a variable and
every variable of the right side occurs on the left. For a legal set, the step relation is the least
relation containing every substitution instance of its pairs and closed under replacement in one
argument of a function symbol.
