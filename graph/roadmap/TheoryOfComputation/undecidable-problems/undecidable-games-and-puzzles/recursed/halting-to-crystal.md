# The reduction from halting to crystal reachability

Fix a single-tape Turing machine $M$ with finitely many states and a finite tape alphabet. There is a computable map from input words $w$ over that alphabet to Recursed levels $L_M(w)$ whose rooms each fit within $15\times20$ tiles. For each $w$, the construction passes through a Post correspondence instance with a prescribed first domino. The following are equivalent:

- $M$ halts on $w$;
- some nonempty sequence of dominoes from the instance starts with the prescribed domino and gives the same concatenated word on top and bottom (repetitions are allowed);
- the player can reach the crystal in $L_M(w)$.

## Depends on

- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [The modified Post correspondence problem](../../post-correspondence-problem/mpcp.md)
- [Crystal reachability in Recursed](crystal-reachability.md)

## Proof depends on

- [Two-stack comparison of the domino words](domino-stack-comparison.md)
- [One-time traversal in Recursed](one-time-traversal.md)
- [Which objects can enter the memory chest](memory-chest-entry.md)
- [The Global-Lock room in Recursed](global-lock.md)
- [Single-tape halting many-one reduces to string rewriting reachability](../../post-correspondence-problem/many-one-reducible-tm0-halts-on-sr.md)
- [Reachability with nonempty sides many-one reduces to MPCP with nonempty words](../../string-rewriting-systems/many-one-reducible-sr-mpcp.md)

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §1, p. 50:2 (reduction from halting); §§3–3.1, pp. 50:6–50:7, and §3.3, pp. 50:12–50:14 (the level construction).
