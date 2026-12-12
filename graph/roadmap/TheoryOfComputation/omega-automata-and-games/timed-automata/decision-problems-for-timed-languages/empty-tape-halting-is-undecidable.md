# Halting from the empty tape is undecidable for deterministic Turing machines

Consider deterministic Turing machines with a blank tape symbol, a designated initial state, and a unique accepting state. The problem of deciding whether such a machine, started with an entirely blank tape, ever reaches its accepting state is undecidable.

## Depends on

None.

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: the opening of the proof of Theorem 7 (the halting problem remains the reduction source under the assumptions that the machine is deterministic, starts with an empty tape, and accepts by reaching a unique accepting state).
