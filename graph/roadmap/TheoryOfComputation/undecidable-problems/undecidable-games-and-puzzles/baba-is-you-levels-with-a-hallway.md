# Baba Is You levels with an unbounded hallway

The model the undecidability result quantifies over: an ordinary finite level with a two-tile-tall corridor running off to one side without end.

**Definition.** In the puzzle game Baba Is You a level is a finite rectangular grid of tiles holding objects, among them *text blocks*; the rules in force are the sentences the text blocks spell out, such as "baba is you" or "flag is win", so pushing a text block changes the rules. If more than six copies of a single object are stacked in one location, the number of those objects on that tile is automatically reset to six, and only finitely many distinct objects are available in the game.

An instance of the problem *baba+2* is such a level with an arbitrarily long, two-tile-tall space appended to one edge. That space begins empty; if tiles enter it their positions are stored and they continue to behave as they would anywhere else; its top and bottom behave like a normal level border; and any objects or text must begin the level inside some finite-sized level. It is a *yes* instance when some finite sequence of moves guarantees that the player reaches the win condition at some point. The "Infinite Loop" and "Too Complex" screens are ignored, being a limit of the game's implementation rather than of its rules, while embedding a genuine paradox in the rules still counts as losing the level, since there is no valid way to continue it; and no rule of the form "empty is …" is ever formed, which in the hallway would create infinitely many objects.

Moves, the formation and resolution of rules — including that a sentence is read along a row or a column — and the effect of properties are those of the game Baba Is You (Hempuli, 2019) as the source uses them; the source fixes no version and gives no formal semantics.

Without the hallway the question of winning is [decidable](solvability-of-ordinary-baba-levels-is-decidable.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

This page leaves the game's own semantics to the game. A full treatment needs pages for a move and its effect on objects, for how text blocks form rules and how a set of rules is resolved, for what a property does to the objects it applies to and in what order properties take effect, and for the win condition — the pieces the retired node's Expansion asked for.

## Sources

- Jonathan Geller, "Baba is You is undecidable", in *2023 IEEE Conference on Games (CoG)*, pp. 1–8, IEEE, 2023, doi:[10.1109/CoG57401.2023.10333219](https://doi.org/10.1109/CoG57401.2023.10333219); read in arXiv:2205.00127v1 ([arXiv](https://arxiv.org/abs/2205.00127v1)), whose published numbering and text were not checked: Section 2.1 for the restrictions of the unmodified game and Section 2.2 for the appended space and the conditions above.
