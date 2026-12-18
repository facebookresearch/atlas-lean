# Coordinatewise Weisfeiler–Leman refinement

For $k\ge1$, take disjoint finite structures $A,B$ of the same relational signature and color the tuples of $A^k\sqcup B^k$ together. Initially two tuples have the same color exactly when matching corresponding entries gives a local isomorphism. To refine a tuple’s color, retain its old color and, **separately** for every coordinate $j$ and old color $c$, count its $j$-neighbors of color $c$ in its own structure. These are the tuples obtained by varying just coordinate $j$. Split a color whenever one of these counts differs.

Stop when a round no longer splits any color. The procedure distinguishes the structures if some stable color occurs on different numbers of tuples in the two structures. This is the $k$-tuple, coordinatewise convention of Grohe and Otto; it does not count a joint vector of replacement colors.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §§1–2, footnote 1 and the algorithm before Theorem 2.4.
