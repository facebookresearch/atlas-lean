# Folding a two-way infinite tape onto a tape with an end marker

Let $T=(\Lambda,S,\Delta)$ be a [Turing machine with a start state and an end state](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/turing-machines-with-an-end-state.md), with distinguished symbol $\alpha_0$, start state $s_0$ and end state $s_{\mathit{end}}\ne s_0$. Its tape is infinite in both directions. There is a Turing machine $M$ in the sense of the page [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md), with the tape alphabet $(\Lambda\times\Lambda)\cup\{\#\}$ and the blank $(\alpha_0,\alpha_0)$, such that:

1. $M$ halts on the blank tape if and only if $T$ [halts from the blank tape](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/halting-from-the-blank-tape.md);
2. if $M$ halts on the blank tape, it enters its halting state while it scans the cell that holds $\#$;
3. with the letters and the states numbered from $0$, the code of $M$, as on the page [The tile set of a Turing machine with an end marker is computable from the machine](tile-set-of-a-turing-machine-is-computable.md), is a primitive recursive function of the code of the table of $T$, as on the page [Compiling partial recursive codes to blank-tape machines with a nonrecurring start state](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/blank-tape-halting-reduction.md).

For $i\ge1$ the first component of cell $i$ of $M$ holds the symbol of $T$ at the position $i-1$, and the second component the symbol at the position $-i$.

## Depends on

- [Turing machines with a start state and an end state](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/turing-machines-with-an-end-state.md)
- [Halting of a Turing machine from the blank tape](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/halting-from-the-blank-tape.md)
- [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md), for the machines with an end marker and for halting on the blank tape
- [The tile set of a Turing machine with an end marker is computable from the machine](tile-set-of-a-turing-machine-is-computable.md), for the code of $M$
- [Compiling partial recursive codes to blank-tape machines with a nonrecurring start state](../../../modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/blank-tape-halting-reduction.md), for the code of the table of $T$

## Proof depends on

None.

## Expansion

Compare the construction with the treatment of two-way infinite tapes in the book cited below.

## Sources

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Section 7.5 (not read; unverified): background, for the simulation of a two-way infinite tape by a one-way infinite tape.
- The statement in this form and its proof are derived here.
