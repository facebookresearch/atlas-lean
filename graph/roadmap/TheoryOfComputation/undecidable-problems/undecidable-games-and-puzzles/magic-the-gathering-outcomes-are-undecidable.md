# Determining the outcome of a game of Magic: The Gathering is undecidable

No algorithm decides, from a given state of a two-player game of Magic: The Gathering in which all remaining moves of both players are forced, which player will win; a universal Turing machine can be embedded in such a game.

**Setting.** The game, its rules, the binary notation for chosen numbers, and forced game states with their outcomes are those of
[Forced game states of Magic: The Gathering](forced-game-states-of-magic-the-gathering.md).

**Theorem (Churchill, Biderman and Herrick).** Determining the outcome of a game of Magic: The Gathering in which all remaining moves are forced is undecidable (Theorem 1). More precisely, for every Turing machine there is a game state, built with tournament-legal cards, in which a designated player wins if and only if the machine halts, and otherwise the game enters a deterministic infinite loop.

## Depends on

- [Forced game states of Magic: The Gathering](forced-game-states-of-magic-the-gathering.md)

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Rogozhin's small universal Turing machines](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/rogozhin-small-universal-turing-machines.md)
- [Forced games of Magic: The Gathering simulate a universal Turing machine](forced-magic-games-simulate-a-universal-machine.md)

## Remarks

The source's claims beyond the statement above.

- As deciding whether a winning move exists is no harder than playing optimally, optimal play in Magic: The Gathering is at least as hard as the halting problem. This answered the question, posed by Demaine and Hearn and by Auger and Teytaud, whether some real-world game, played under its usual rules, has undecidable perfect play; the source conjectures that optimal play is at least as hard as $\emptyset^{(\omega)}$.

## Sources

- Alex Churchill, Stella Biderman and Austin Herrick, "Magic: The Gathering is Turing complete", in *10th International Conference on Fun with Algorithms (FUN 2021)*, Leibniz International Proceedings in Informatics 157, paper 9, pp. 9:1–9:19, 2020, doi:[10.4230/LIPIcs.FUN.2021.9](https://doi.org/10.4230/LIPIcs.FUN.2021.9); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol157-fun2021/LIPIcs.FUN.2021.9/LIPIcs.FUN.2021.9.pdf)): Theorem 1 in Section 1, the binary-notation convention of Section 2, the construction of Sections 3 and 4, and the discussion, Open Problem 3 and Conjecture 4 of Section 5; the preprint is arXiv:1904.09828v2.
