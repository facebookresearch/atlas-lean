# Solvability of Baba Is You levels with an unbounded hallway is undecidable

Deciding whether a level of the block-pushing puzzle game Baba Is You can be won becomes undecidable once a two-tile-tall hallway of unbounded length is attached to one side of the level.

**Theorem.** The problem [baba+2](baba-is-you-levels-with-a-hallway.md) is undecidable.

The reduction is from the correspondence problem with five pairs over a binary alphabet, and runs in polynomial time.

## Depends on

- [Baba Is You levels with an unbounded hallway](baba-is-you-levels-with-a-hallway.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for five pairs of words](../post-correspondence-problem/the-post-correspondence-problem-is-undecidable-f.md)
- [Reducing the correspondence problem to a binary alphabet](../post-correspondence-problem/many-one-reducible-pcp-bool.md), which maps each domino in place and so keeps the number of pairs

## Remarks

The source's claims beyond the statement above. "It is likely that other similarly small modifications to the rules of the game could also lead to this same undecidability result. In particular, removing the cap of the number of copies of an object which may be present on one tile should enable the construction of a counter machine for a proof along the same lines as the proof that Braid is undecidable given in [5]." (arXiv:2205.00127v1, Section 4).

## Expansion

The construction itself is carried by the source's level diagrams and is not stated here. From an instance of the binary five-pair problem the level holds five button gadgets, one per pair, with a timer gadget and a duplication gadget per pair whose arrangement of lava and ice objects is read off the two words of the pair. Until the player pushes a wall text down, the only possible moves are pushing the text "is" up in the button gadgets in some order, and each push replicates the tiles of the corresponding pair in two rows at the bottom of the level, which extend into the hallway: the top words appear in one row with lava for 1, the bottom words in the other with lava for 0, read in the reverse order of the pushes. The only winning rule is "level without lava and without ice is win", and pushing the wall down removes the tiles exactly when the two rows are complementary in every column, that is, when the chosen indices solve the instance. The level has size polynomial in the instance. A page for the gadgets and a page for that equivalence need the published diagrams.

## Sources

- Jonathan Geller, "Baba is You is undecidable", in *2023 IEEE Conference on Games (CoG)*, pp. 1–8, IEEE, 2023, doi:[10.1109/CoG57401.2023.10333219](https://doi.org/10.1109/CoG57401.2023.10333219); read in arXiv:2205.00127v1 ([arXiv](https://arxiv.org/abs/2205.00127v1)), whose published numbering and text were not checked: Section 3, with the equivalence at its end, and Section 4.
