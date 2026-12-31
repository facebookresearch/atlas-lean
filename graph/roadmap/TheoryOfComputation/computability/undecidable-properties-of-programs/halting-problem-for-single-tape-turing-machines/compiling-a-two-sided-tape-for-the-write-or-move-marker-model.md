# Compiling a two-sided tape and its input for a machine with a left-end marker

Fix a deterministic [single-tape Post–Turing machine](../../../turing-machines/single-tape/single-tape-post-turing-machines/a-transition-table-for-one-tape.md) $M$ over a finite alphabet $\Gamma$ with a blank, decidable equality and a primitive recursive coding. Fix a finite set of states containing the initial state and closed under every defined transition of $M$. The full state set need not be finite. Each table entry either halts, writes one symbol without moving, or moves one cell without writing; a nonhalting entry also gives the next state.

On input $w\in\Gamma^*$, the tape of $M$ is indexed by $\mathbb Z$. The word starts at cell $0$ and extends to the right, all remaining cells are blank and the head starts at $0$.

There is a computable function of $w$ that produces a finite [machine with a left-end marker](../../../../Logic/temporal-logic/interval-temporal-logics/turing-machines-with-a-left-end-marker.md) $A_w$ such that

$$
M\text{ halts on }w \quad\Longleftrightarrow\quad A_w\text{ halts from the empty tape}.
$$

The target starts on the marker in cell $0$ with all positive cells blank. It has a single halt state. Every other state has a transition for every scanned symbol, always moving right on the marker and otherwise either writing or moving, not both. Its states and symbols are numbered by natural numbers. The output uses any fixed primitive recursive structural encoding, with primitive recursive decoding, of the two finite sets, initial and halt states, blank and transition table. The input word uses the list coding of its letters.

## Depends on

- [A transition table for one tape](../../../turing-machines/single-tape/single-tape-post-turing-machines/a-transition-table-for-one-tape.md)
- [A focused cell and two blank-ended tails](../../../turing-machines/single-tape/turing-machine-tapes/a-focused-cell-and-two-blank-ended-tails.md)
- [Halting of a single-tape machine](tm0-halts-on.md)
- [Turing machines with a left-end marker and their computation from the empty tape](../../../../Logic/temporal-logic/interval-temporal-logics/turing-machines-with-a-left-end-marker.md)

## Proof depends on

- [Primitive recursive coding of a finite type](primcodable-of-fintype.md), for numbering the fixed finite table and the paired tape symbols
- [Successor iterate applies the function after iterating](../../../turing-machines/deterministic-state-transition-systems/run-steps-succ.md), for the simulation after the initialization steps

## Expansion

- Verify the finite-table construction and the simulation invariant, in particular both directions of the crossing between cells $-1$ and $0$ and the initialization for an empty word.

## Sources

- For the source machine, Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Computability/TuringMachine/PostTuringMachine.lean`, lines 116–181 (instructions, table, step, initial configuration, evaluation and support), and `Mathlib/Computability/TuringMachine/Tape.lean`, lines 488–494 (input placement).
- For the target convention, D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic **18**(3), Article 22 (2017), doi:10.1145/3105909; arXiv:1604.03515v5, §4.2, pp. 14–15 (not read; unverified).
- Folding a doubly infinite tape onto two tracks of a semi-infinite tape is classical. See J. Hopcroft, R. Motwani and J. Ullman, *Introduction to Automata Theory, Languages, and Computation*, 3rd ed., Pearson (`hopcroft3eautomata`), section “Turing Machines with Semi-infinite Tapes” (not read; unverified).

The reduction for these two conventions is derived here.
