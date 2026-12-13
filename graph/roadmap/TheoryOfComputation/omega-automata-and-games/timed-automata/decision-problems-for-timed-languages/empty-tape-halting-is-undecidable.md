# Halting from the empty tape is undecidable for deterministic Turing machines

A deterministic Turing machine has a finite set $Q$ of control states, among them an initial state and a unique accepting state $q_{\mathrm{acc}}$, a finite tape alphabet $\Sigma$ containing a blank symbol $B$, and a transition function $\delta$ specifying for each control state $q$ and tape symbol $a$ a triple $\delta(q, a) = (d, q', b)$ consisting of a head direction $d \in \{\leftarrow, \cdot, \rightarrow\}$, a new state $q'$ and a letter $b$ written onto the tape in place of $a$. Started on the empty tape, every cell of which holds $B$, the machine accepts when it reaches $q_{\mathrm{acc}}$.

The problem of deciding whether such a machine, started in its initial state on the empty tape, accepts is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2, Section 6: the opening of the proof of Theorem 7, "To prove Theorem 7 we code the halting problem of a Turing machine. We can assume that the Turing machine starts the empty tape and accepts by reaching a unique accepting state $q_{acc}$. Furthermore, we assume that the machine is deterministic, i.e., we have a transition function $\delta$ specifying for each control state $q$ and tape symbol $a$ a triple $\delta(q, a) = (d, q', b)$ consisting of a head direction $d \in \{\leftarrow, \cdot, \rightarrow\}$, new state $q'$ and letter $b$ to be written onto the tape in place of $a$", the blank symbol $B$ of the tape alphabet, and Lemma 12 ("Started with the empty tape, the machine $M$ accepts if and only if …").
