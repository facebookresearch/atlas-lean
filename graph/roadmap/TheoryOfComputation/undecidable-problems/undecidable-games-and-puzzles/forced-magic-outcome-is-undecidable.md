# The outcome of forced play in Magic: The Gathering is undecidable

No algorithm determines the outcome from every reachable two-player Magic position in which all remaining moves are forced. Even on positions reached with standard-size tournament-legal decks, where neither chance nor hidden information matters, no algorithm always halts and correctly distinguishes an Alice win from a draw. This is a question about what happens **from the given position**, not whether Alice can force that position from an arbitrary opening hand.

**Proof sketch (Churchill, Biderman and Herrick, Theorem 1).** From a machine and input, the authors build a position whose forced play makes Alice win if the computation halts and otherwise results in a draw. An outcome algorithm on these positions would therefore decide the halting problem.

## Remarks

The source's claims beyond the statement above. In §5 the authors write: “As determining the existence of a winning move is no harder than optimal play, this also establishes that optimal play in Magic is at least as hard as the halting problem.” This answers the question about undecidable perfect play in a real-world game that they credit to Demaine and Hearn and to Auger and Teytaud (§§1.1–1.2). The stronger assertion, “Playing Magic: The Gathering optimally is at least as hard as $\emptyset^{(\omega)}$,” is their Conjecture 4, not Theorem 1.

## Depends on

- [Forced-play outcomes in Magic](magic-forced-play-outcomes.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A forced Magic position encodes halting as an Alice win](magic-encodes-halting-as-a-win.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- A. Churchill, S. Biderman and A. Herrick, [“Magic: The Gathering Is Turing Complete”](https://doi.org/10.4230/LIPIcs.FUN.2021.9), *FUN 2021*, LIPIcs 157 (2020), article 9, pp. 9:1–9:19: Theorem 1 (§1), §§4.6 and 5; for the discussion of strategic play, §5.1, Open Problem 3 and Conjecture 4. [Published paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol157-fun2021/LIPIcs.FUN.2021.9/LIPIcs.FUN.2021.9.pdf); [preprint, arXiv:1904.09828v2](https://arxiv.org/abs/1904.09828v2).
