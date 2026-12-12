# The weak bijective game lies between consecutive counting logics

For finite nonempty simple graphs $G,H$, weak bijective two-pebble equivalence is exactly $C^2$-equivalence. For every $k\ge3$ the implications are

$$
G\equiv_C^k H\quad\Longrightarrow\quad G\equiv_C^{<k}H\quad\Longrightarrow\quad G\equiv_C^{k-1}H.
$$

The middle relation uses the weak bijective game with $k$ pebbles, not the ordinary bijective game with $k-1$.

## Proof sketch

At capacity the weak game tells Duplicator which old pair will be removed before Duplicator names a bijection, but tests the new pair against the old pair as well. The two-pebble case has only one old pair to designate.

## Depends on

- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)
- [The weak bijective pebble game](weak-bijective-game.md)

## Proof depends on

- [The bijective pebble game characterizes counting logic](counting-game-characterization.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.1.2, comparison of the rules and Observation 5.13; §5.2, alternative presentation of the game.
