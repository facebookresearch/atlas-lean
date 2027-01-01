# The two halting outcomes on the blank tape are recursively inseparable

Consider [deterministic one-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md) with the initial state $0$ and the two halting states $1$ and $2$, coded by natural numbers through their numbers of symbols and states and their transition tables, with computable encoding and decoding and decidable code validity. For $i\in\{1,2\}$ let $H_i\subseteq\mathbb N$ be the set of the codes of the machines whose run on the blank tape, that is, on the empty input word, reaches the state $i$.

Then $H_1$ and $H_2$ are [recursively inseparable](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md): they are disjoint, and no decidable set contains $H_1$ and is disjoint from $H_2$.

## Depends on

- [Deterministic local one-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md)
- [Accepting language](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/rerouting-the-two-halting-states-of-a-one-tape-m/accepting-language.md) and [rejecting language](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/rerouting-the-two-halting-states-of-a-one-tape-m/rejecting-language.md), for the runs that reach the states $1$ and $2$
- [Recursive inseparability](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)

## Proof depends on

- [Existence of a recursively inseparable enumerable pair](../../../../Logic/model-theory/undecidable-theories/essentially-undecidable-theories/recursively-inseparable-enumerable-pairs.md)
- [Computable maps preserving both sides of an inseparable pair](../../../../Logic/model-theory/undecidable-theories/map.md)
- [Merging two partial recursive functions on the natural numbers](../../decidable-and-recognizable-predicates/merging-two-partial-recursive-functions.md)
- [A two-valued partial recursive function as the halting state on the blank tape](a-two-valued-partial-function-as-the-halting-state.md), for the machine that writes its input and then computes the merged function

## Expansion

The one-tape machine that the proof uses has a page, listed last above. It remains to find the statement in the literature on recursively inseparable sets and to cite it with an exact locator.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, doi:10.1007/978-3-642-59207-2, §3.1.1, pp. 89–90 (not read; unverified), as background, for machines with two halting states.

The statement in this form and its proof are derived here.
