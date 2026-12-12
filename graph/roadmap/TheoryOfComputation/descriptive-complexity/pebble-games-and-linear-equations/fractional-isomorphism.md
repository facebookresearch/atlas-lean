# Fractional isomorphism and two-variable counting logic

Two finite nonempty simple graphs satisfy the same $C^2$ sentences if and only if they are fractionally isomorphic: for their adjacency matrices $A,B$ there is a nonnegative real matrix $X$ with every row and column sum equal to $1$ and $AX=XB$. Equivalently, starting both graphs with one vertex color, stable color refinement does not distinguish them.

## Proof sketch

From equivalent stable partitions, put the reciprocal of the class size on each matched block of the matrix and zero elsewhere. Conversely, from $X$ the proof uses the partitions induced by $XX^\top$ and $X^\top X$ to recover equivalent stable partitions.

## Depends on

- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [Integer and intermediate real levels of graph isomorphism](real-isomorphism-levels.md)
- [Vertex color refinement](../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)

## Proof depends on

- [Vertex color refinement characterizes two-variable counting equivalence](vertex-colors-and-two-variables.md)
- [The bijective pebble game characterizes counting logic](counting-game-characterization.md)
- [Stable partition arguments for fractional and Boolean isomorphism](proof-components/stable-partition-arguments.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §1, p. 3; §4.1, Theorem 4.3 (Tinhofer) and the discussion of Ramana, Scheinerman and Ullman.
