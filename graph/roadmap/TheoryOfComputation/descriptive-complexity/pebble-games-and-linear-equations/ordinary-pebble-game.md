# The ordinary reusable pebble game

Fix $k\ge1$ and two finite structures $A,B$ of the same relational signature. Start with $k$ labeled pairs of pebbles off the board. In each round Spoiler chooses a label and places its pebble on any element of either structure, reusing the label if it is already on the board. Duplicator places the matching pebble on an element of the other structure. The other labels do not move.

The position consists of the elements paired by the labels currently on the board. Duplicator wins if after every round this position is a local isomorphism. There is no bound on the number of rounds.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §2, before Theorem 2.1.
- L. Libkin, *Elements of Finite Model Theory* (Springer, 2004), [author’s copy](https://www.cs.toronto.edu/~libkin/fmt/fmt.pdf), Definition 11.4.
