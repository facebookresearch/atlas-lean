# Finite-budget communication charge for public-mask disjointness

On two subsets of a
finite universe, charge two units when a set is empty or no rounds remain. Otherwise charge
two plus twice the sum of the current sizes, independently sample two uniform masks, force
each mask to contain its owner's set, and continue with the intersections with the opposite
masks. The value is the resulting expected total charge.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
