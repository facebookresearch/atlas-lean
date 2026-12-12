# LONG CHOICE is in TFNP

For every fixed polynomial circuit-size bound, LONG CHOICE
is a total search problem: iterated majority choices in `{0,1}ⁿ` yield `n + 1` distinct
objects with the suffix homogeneity specified by `IsSolution`.

We use the positive dimension convention `n ≥ 1`, a standard Boolean gate basis,
and unary storage of the dimension so solution length is polynomial in input length.
Malformed inputs receive the empty answer to make the bitstring relation total.

## Sources

- Amol Pasarkar, Christos Papadimitriou and Mihalis Yannakakis, "Extremal Combinatorics, Iterated Pigeonhole Arguments and Generalizations of PPP", ITCS 2023, arXiv:2209.07625, Theorem 2.
