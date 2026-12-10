# Cycles of a mapped list

Let `R` be a digraph relation on the integers and let `f` map
list entries to integers, injectively on the entries of `c`. Then `c.map f` is a cycle for `R`
if and only if `c` is nonempty, has no duplicates, and its consecutive pairs, including the
last-to-first pair, map to edges of `R`.
