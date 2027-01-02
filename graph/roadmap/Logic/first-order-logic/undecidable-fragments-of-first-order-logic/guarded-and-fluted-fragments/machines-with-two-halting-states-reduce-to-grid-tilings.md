# Machines with two halting states reduce to grid tiling systems

Code [deterministic one-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md) and finite [grid tiling systems](grid-tiling-system.md) by natural numbers, a system with the tiles $0,\dots,n-1$ by $n$ and its two $n\times n$ Boolean adjacency matrices, with computable encoding and decoding and decidable code validity.

There is a computable function that assigns to the code of every such machine $M$ the code of a grid tiling system $\mathcal C_M$ with the following properties.

1. If the run of $M$ on the blank tape halts in the state $1$, then $\mathcal C_M$ admits a [periodic tiling](periodic-natural-number-grid-tiling.md) of $\mathbb N^2$.
2. If the run of $M$ on the blank tape halts in the state $2$, then $\mathcal C_M$ admits [no tiling](natural-number-grid-tiling.md) of $\mathbb N^2$.

No position of the grid has a prescribed tile. Nothing is claimed for a machine that does not halt.

## Depends on

- [Deterministic local one-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md)
- [Accepting language](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/rerouting-the-two-halting-states-of-a-one-tape-m/accepting-language.md) and [rejecting language](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/rerouting-the-two-halting-states-of-a-one-tape-m/rejecting-language.md), for the runs that reach the states $1$ and $2$
- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)

## Proof depends on

None.

## Expansion

This is the hard step of the theorem on [periodic tilings and failure to tile](periodic-tiling-and-failure-to-tile-are-inseparable.md), as no tile is prescribed. A good expansion follows the construction in the cited appendix. It needs pages for a tiling system that forces regions of unbounded size in which a computation from the blank tape can be written, also asked for on the page [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md), for the simulation of $M$ in these regions, for the absence of tilings when $M$ halts in the state $2$, and for the periodic tiling when $M$ halts in the state $1$.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, doi:10.1007/978-3-642-59207-2, §3.1.1, Theorem 3.1.7 with the reduction property, pp. 89–90; C. Allauzen and B. Durand, Appendix A of the same book, §A.5, pp. 419–420 (not read; unverified).
