# Extend Decision Tree

The causal order on `R` that follows the decision tree, branching on the revealed values, with
 each newly queried coordinate shared (not resampled). A node whose coordinate is not in `R` is
 skipped along the branch given by `known`; at a leaf the remaining coordinates of `R` are revealed
 in the order of `Finset.toList`, each resampled independently.
