# Halting from the empty tape is undecidable for deterministic Turing machines

A deterministic single-tape Turing machine in Linz's model has finite sets of states and tape symbols, a blank tape symbol, and a partial transition function $\delta : Q \times \Gamma \to Q \times \Gamma \times \{L,R\}$. A transition $\delta(q,a) = (q',b,d)$ enters state $q'$, writes $b$, and moves the head one cell in direction $d$.

The problem of deciding whether such a machine, started in its initial state with an entirely blank tape, eventually halts is undecidable.

## Depends on

- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- P. Linz, *An Introduction to Formal Languages and Automata*, 6th ed., Jones & Bartlett Learning, 2016, Section 9.1.1 (the deterministic single-tape model) and Chapter 12, subsection "The Blank-Tape Halting Problem" (constructing, from a machine $M$ and input $w$, a machine $M_w$ that writes $w$ on a blank tape and then simulates $M$).
- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: the opening of the proof of Theorem 7 (the reduction uses a deterministic blank-tape machine normalized to accept by reaching a unique accepting state).
