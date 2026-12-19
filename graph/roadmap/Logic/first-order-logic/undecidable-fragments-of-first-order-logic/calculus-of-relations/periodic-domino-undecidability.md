# The periodic domino problem on the integer plane is undecidable

There is no algorithm deciding whether a finite domino system admits a [periodic tiling of the integer plane](periodic-domino-tilings.md).

More precisely, there is a computable construction taking a single-tape Turing machine $M$ to a finite domino system $\mathcal D_M$ such that

$$
M\text{ halts on the blank tape}
\quad\Longleftrightarrow\quad
\mathcal D_M\text{ admits a periodic tiling of }\mathbb Z^2.
$$

## Depends on

- [Periodic domino tilings of the integer plane](periodic-domino-tilings.md)
- [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md)
- [The machine of a single-tape code](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Bounded halting of a single-tape machine](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/halts-within.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Link the simulation of halting on a fixed input by a machine started on a blank tape. For the tiling construction, separate the computation zones of Appendix A.4 from the change to the frames in Appendix A.5. The two directions to check are that a halting computation supplies a square that repeats, and that a periodic tiling must contain a frame witnessing termination.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, [authors’ copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), Definition 3.1.2 and the comparison with edge colours (p. 89), Definition 3.1.5 (p. 90), and C. Allauzen and B. Durand, Appendix A.4–A.5 (pp. 415–420, especially the reduction on p. 419).
