# Baba Is You levels with an unbounded hallway

The model the undecidability result quantifies over: an ordinary finite level with a two-tile-tall corridor running off to the right without end.

**Definition.** In the puzzle game Baba Is You a level is a finite rectangular grid of tiles holding objects, among them *text blocks*; the rules in force are the sentences the text blocks spell out in a row or a column, such as "baba is you" or "flag is win", so pushing a text block changes the rules. At most six copies of an object may share a tile, and there are finitely many kinds of object. An instance of the problem *baba+2* is such a level with a hallway two tiles tall and unbounded to the right attached to its right side, whose top and bottom behave like the level border and into which objects may move arbitrarily far. It is a *yes* instance when some finite sequence of moves guarantees that the player reaches the win condition at some point, where the game's "Too Complex" and "Infinite Loop" screens are ignored in any state whose rules have a valid interpretation, and no rule of the form "empty is …" is ever formed.

Without the hallway a level has boundedly many reachable states, since the grid is finite and each tile holds at most six copies of finitely many kinds of object.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jonathan Geller, "Baba is You is undecidable", in *2023 IEEE Conference on Games (CoG)*, pp. 1–8, IEEE, 2023, doi:[10.1109/CoG57401.2023.10333219](https://doi.org/10.1109/CoG57401.2023.10333219); read in arXiv:2205.00127v1 ([arXiv](https://arxiv.org/abs/2205.00127v1)), whose published numbering and text were not checked: Section 1, where baba+2 is defined, and Section 2.1 for the restrictions on an ordinary level.
