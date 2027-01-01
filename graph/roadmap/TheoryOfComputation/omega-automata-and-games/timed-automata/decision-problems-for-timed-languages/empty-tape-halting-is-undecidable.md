# Halting from the empty tape is undecidable for deterministic Turing machines

A deterministic Turing machine here has a finite tape alphabet that contains a blank symbol, and a finite deterministic control, which reads and rewrites one tape symbol, moves left, right or stays, and chooses its next state. All cells of the tape start blank. Acceptance means visiting the designated state.

The problem of deciding whether such a machine, started in its initial state on the empty tape, accepts is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2, §6, proof of Theorem 7 and Lemma 12: deterministic blank-tape acceptance by reaching a designated state.
