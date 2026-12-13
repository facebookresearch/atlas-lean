# Cp block derivative and update

Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, factor matrices and observed entries. In particular the positive
and negative terms come from the degree and adjacency matrices, respectively, not from taking
the positive and negative parts of the *already subtracted* gradient.

For nonnegative inputs the ratio, where its denominator is positive, stays nonnegative. A fixed
entry is exactly one satisfying complementary slackness; this does not assert dual feasibility
at a zero entry. Updating a whole block with defined ratios cannot increase the objective when
the other two factors are held fixed. This declaration updates the first-mode factor `A`; the
corresponding rules for the other two factors, obtained by permuting the data, mask, graphs and
factors together, are not proved here. No ratio at zero denominator or convergence of the factors
is specified.
