# Halting from the empty tape is undecidable for deterministic Turing machines

A deterministic single-tape Turing machine in Keller's model has a finite set $Q$ of nonhalting states, two halting states $h_a$ and $h_r$, a finite tape alphabet $\Gamma$ containing a blank symbol, and a transition function
$\delta : Q \times \Gamma \to (Q \cup \{h_a,h_r\}) \times \Gamma \times \{L,R,S\}$.
A transition simultaneously changes state, writes a tape symbol, and moves the head left, right, or not at all. The machine halts upon entering $h_a$ or $h_r$.

The problem of deciding whether such a machine, started in its initial state with an entirely blank tape, eventually halts is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- R. M. Keller, ["Turing Machines"](http://www.cs.hmc.edu/courses/2003/fall/cs81/tm.2.pdf), Harvey Mudd College, 15 October 2003, slides 3--7 (the deterministic single-tape model and its halting states) and 45--48 (the undecidability of the halting problem and the reduction to blank-tape halting).
- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: the opening of the proof of Theorem 7 (the reduction uses a deterministic blank-tape machine normalized to accept by reaching a unique accepting state).
