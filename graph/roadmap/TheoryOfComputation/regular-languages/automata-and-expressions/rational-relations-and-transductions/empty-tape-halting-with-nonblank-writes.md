# Empty-tape halting for machines that write a nonblank at every step is undecidable

No algorithm decides, given the finite description of the following deterministic machine $M$, whether $M$ halts when started on an entirely blank tape. The machine varies; the initial tape does not.

There is one tape, infinite in both directions. Let $Q$ and $\Gamma$ be finite nonempty sets of states and nonblank tape symbols, $q_0\in Q$ the initial state, $F\subseteq Q$ the accepting states, and $\bot\notin\Gamma$ the blank. The transition table is a partial function

$$
\delta:Q\times(\Gamma\cup\{\bot\})\rightharpoonup Q\times\Gamma\times\{L,R\}.
$$

The head starts on a blank in state $q_0$. The run halts on reaching an accepting state or a state and scanned symbol for which the table has no entry. Otherwise it changes state, writes the prescribed **nonblank** symbol and moves one cell in the prescribed direction. Halting includes stopping at an undefined entry outside $F$; it is not the same as accepting.

To see why forbidding writes of the physical blank does not help decide halting, start with a standard deterministic machine on a two-sided blank tape, with left-or-right moves. Use a fresh nonblank letter to represent a *written* blank. Give a physical blank and that letter the same read rules, and replace every write of a blank by a write of the letter. Keep the head moves and states unchanged, including the halting states and undefined entries. Decoding the fresh letter as a blank identifies the initial tapes and preserves the scanned symbol at every step, so the new machine halts exactly when the original does.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section VI, Definition 18 and the paragraphs immediately before Lemma 19: the model, its halting configurations and the undecidability of empty-input halting used in that lemma.
- P. Linz, *An Introduction to Formal Languages and Automata*, 6th ed., Jones & Bartlett Learning, Chapter 12, blank-tape halting reduction (Figure 12.3; [chapter slides](https://www.cs.csustan.edu/~mmartin/teaching/CS4410F18/Linz_CH12.pdf)). This is the classical blank-tape problem; the transition convention above is that of Burjons, Frei and Raszyk.
