# Canonical decision tree of a CNF

A leaf `false` if some clause is empty, a leaf
`true` if no clause remains; otherwise query, in order, all variables of the first clause,
restrict the formula by the answers and recurse. The `fuel` bounds the recursion depth; with
fuel exceeding the number of variables it is never exhausted. The out-of-fuel leaf is
unreachable under that convention.
