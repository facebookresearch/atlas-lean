# Full counting equivalence separates graphs that the weak game cannot

For every $k\ge3$ there exist finite graphs $G,H$ such that $G\equiv_C^{<k}H$ but $G\not\equiv_C^k H$: Duplicator wins the weak bijective $k$-pebble game, but Spoiler wins the ordinary bijective $k$-pebble game.

## Proof sketch

The construction inserts a threshold gadget at every edge of the complete graph before passing to its parity companions. In the alternative presentation of §5.2 (p. 37), both games retain at most $k-1$ pairs between rounds. At capacity, both test the enlarged position with the new pair **before** removing the designated old pair. What differs is the order of the choices: in the full game Duplicator commits to a bijection before Spoiler names the old pair; in the weak game Spoiler names that pair first. In both games Spoiler then selects the new pair from the bijection.

## Depends on

- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [The weak bijective pebble game](weak-bijective-game.md)
- [The bijective pebble game](bijective-pebble-game.md)

## Proof depends on

- [Parity companions of a multigraph](parity-companions.md)
- [Moving information across a threshold gadget](proof-components/threshold-gadget-strategies.md)
- [The bijective pebble game characterizes counting logic](counting-game-characterization.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.2, Theorem 5.17(2) and its proof, including footnote 6 on encoding colors.
