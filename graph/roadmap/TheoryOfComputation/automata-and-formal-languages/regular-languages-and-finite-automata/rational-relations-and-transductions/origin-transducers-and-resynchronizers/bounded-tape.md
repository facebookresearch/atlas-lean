# Bounded tape use on empty input

Consider a deterministic single-tape Turing machine $M$ with finite state set $Q$, initial state $q_0$, final
state $q_f$, finite tape alphabet $A$ and blank symbol $B\in A$. On empty input the run starts in $q_0$ with
all cells of the tape blank and the head at cell $0$. The cells are indexed by $\mathbb Z$. Unlike a machine
that can leave its head in place, this machine has transition table

$$
\delta:Q\times A\longrightarrow Q\times A\times\{\mathrm{left},\mathrm{right}\}.
$$

The table specifies the next state, the symbol to write and the direction to move one cell. Count the run up to
and including its first visit to $q_f$, or for all time if there is no such visit.

Write $M\in\mathrm{BoundTape}$ if there is an integer $K\ge 0$ such that every finite prefix of this run visits
at most $K$ distinct tape cells, counting the initial cell. This is a bound on the visited cells, not on the
number of steps. No bound is supplied with $M$.

## Depends on

- [Halting of a Turing machine from the blank tape](../../../../../Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/arbitrary-arrow-update-logic-undecidability/halting-from-the-blank-tape.md)

## Proof depends on

None.

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §5, definition of BoundTape, and §5.1, machine conventions, p. 58:10.
- D. Kuperberg and J. Martens, [*Regular resynchronizability of origin transducers is undecidable*](https://arxiv.org/pdf/2002.07558v3), full version, arXiv:2002.07558v3 (2020), §5.1, p. 51:11, and Appendices A.6–A.7, p. 51:19 (expansion at both ends of the represented tape and the empty-input convention).
