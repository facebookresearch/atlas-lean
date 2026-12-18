# The weak counting game separates graphs equivalent in one fewer variable

For every $k\ge3$ there exist finite graphs $G,H$ such that $G\equiv_C^{k-1}H$ but $G\not\equiv_C^{<k}H$: Duplicator wins the bijective game with $k-1$ pebbles, but Spoiler wins the weak bijective game with $k$ pebbles.

## Proof sketch

The witnesses are built from the two parity companions of the complete graph on $k$ vertices. The weak game can expose the odd parity at the distinguished vertex; with one fewer pebble Duplicator maintains a consistent partial pairing.

## Depends on

- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [The weak bijective pebble game](weak-bijective-game.md)
- [The bijective pebble game](bijective-pebble-game.md)

## Proof depends on

- [Parity companions of a multigraph](parity-companions.md)
- [The bijective pebble game characterizes counting logic](counting-game-characterization.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.2, Theorem 5.17(1) and its proof, including footnote 6 on encoding colors.
