# Cp block derivative and update

Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, factor matrices and observed entries. In particular the positive
and negative terms come from the degree and adjacency matrices, respectively, not from taking
the positive and negative parts of the *already subtracted* gradient.

Assume the regularization weight, the observed data and all three factors are nonnegative.
At an entry with positive denominator, the updated value is nonnegative and is fixed exactly
when complementary slackness holds; this does not assert dual feasibility at a zero entry.
If all denominators are positive, updating the block cannot increase the objective when the
other two factors are held fixed. This declaration updates the first-mode factor `A`; the
corresponding rules for the other two factors, obtained by permuting the data, mask, graphs and
factors together, are not proved here. No ratio at zero denominator or convergence of the factors
is specified.

## Sources

- The first-mode derivative, entry update and block descent statements are proved here.
