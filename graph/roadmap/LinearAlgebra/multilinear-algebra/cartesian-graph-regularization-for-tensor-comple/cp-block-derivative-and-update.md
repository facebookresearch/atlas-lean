# Cp block derivative and update

Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, factor matrices and observed entries. In particular the positive
and negative terms come from the degree and adjacency matrices, respectively, not from taking
the positive and negative parts of the *already subtracted* gradient.

Assume the regularization weight, the observed data and all three factors are nonnegative.
At an entry where the positive term is strictly positive, multiply the current entry by the
negative term divided by the positive term. The result is nonnegative, and it equals the current
entry exactly when that entry times the objective's derivative along it is zero; this does not
assert dual feasibility at a zero entry. If the positive term is strictly positive at every
entry, updating the whole first-mode factor this way, with the other two factors held fixed,
cannot increase the objective. This declaration updates the first-mode factor $A$; the
corresponding rules for the other two factors, obtained by permuting the data, mask, graphs and
factors together, are not proved here. No update guarantee at a zero denominator, result for
another mode, or convergence claim is made here.

## Sources

- The first-mode derivative, entry update and block descent statements are proved here.
