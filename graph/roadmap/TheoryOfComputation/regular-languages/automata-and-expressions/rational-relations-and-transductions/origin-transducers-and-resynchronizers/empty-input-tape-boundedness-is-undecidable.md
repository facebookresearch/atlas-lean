# Tape boundedness on empty input is undecidable

Given a deterministic single-tape Turing machine $M$, start it on empty input, with every tape
cell blank. Write $M\in\mathrm{BoundTape}$ if there exists an integer $K$ such that the head
visits at most $K$ distinct tape cells during the entire run. The bound may depend on $M$ and is
not supplied as input. A run need not halt to satisfy this condition: it may stay in a finite
segment forever.

No algorithm decides, from a finite description of $M$, whether $M\in\mathrm{BoundTape}$.

The linked single-tape halting result fixes the machine and varies its input. Linz’s blank-tape
reduction takes a machine $N$ and a word $w$ and effectively builds a machine $N_w$ that, on a
blank tape, writes $w$ and starts $N$ on it. Thus $N_w$ halts on a blank tape exactly when $N$
halts on $w$. This gives the blank-tape halting problem used by Kuperberg and Martens.

Their reduction takes a blank-tape machine and simulates it while appending each successive
configuration to a history on the simulator’s tape. A halting computation leaves a finite
history. An infinite computation writes an unbounded history, even when the simulated machine
repeats a configuration. Hence the simulator uses bounded tape exactly when the original machine
halts.

## Depends on

- [The machine of a single-tape code](../../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5 (the decision problem) and Appendix A.7, Lemma 39 (from blank-tape halting to tape boundedness).
- P. Linz, *An Introduction to Formal Languages and Automata*, 6th ed., Jones & Bartlett Learning, chapter 12, Figure 12.3. The [chapter handout](https://www.cs.csustan.edu/~mmartin/teaching/CS4410F18/Linz_CH12.pdf#page=2), dated November 26, 2018, p. 2 (“The Blank-Tape Halting Problem”), gives the machine-and-input reduction.
