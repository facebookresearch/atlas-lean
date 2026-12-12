# Solvability of an ordinary Baba Is You level is decidable

A level without the hallway has finitely many reachable states, so an algorithm can decide whether it can be won.

**Theorem.** It is decidable whether a [Baba Is You level](baba-is-you-levels-with-a-hallway.md) without the unbounded hallway can be won, that is, whether some finite sequence of moves guarantees that the player reaches the win condition at some point, with the "Infinite Loop" and "Too Complex" screens ignored.

Under the game's restrictions — the automatic reset to six copies of an object on one tile, and finitely many distinct objects on a finite grid — the number of states reachable from a level is bounded by an exponential in its size, and the question is decided by searching them.

## Depends on

- [Baba Is You levels with an unbounded hallway](baba-is-you-levels-with-a-hallway.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Jonathan Geller, "Baba is You is undecidable", in *2023 IEEE Conference on Games (CoG)*, pp. 1–8, IEEE, 2023, doi:[10.1109/CoG57401.2023.10333219](https://doi.org/10.1109/CoG57401.2023.10333219); read in arXiv:2205.00127v1 ([arXiv](https://arxiv.org/abs/2205.00127v1)), whose published numbering and text were not checked: Section 2.1.
