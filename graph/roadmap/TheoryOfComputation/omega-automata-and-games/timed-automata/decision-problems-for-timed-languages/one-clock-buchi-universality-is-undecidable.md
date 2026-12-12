# Universality of one-clock timed Büchi automata is undecidable

In the source's convention, a timed $\omega$-word over a finite alphabet $\Sigma$ is an infinite sequence $(a_1,t_1)(a_2,t_2)\cdots$ with $a_i \in \Sigma$ and strictly increasing nonnegative time stamps $t_1 < t_2 < \cdots$; the time stamps are not required to diverge. A run of a nondeterministic timed Büchi automaton is accepting when it visits an accepting state infinitely often. The linked definition page instead uses timed words whose time stamps are unbounded above; the theorem here is meant in the source's convention.

The problem of deciding whether a nondeterministic timed Büchi automaton with one clock accepts every such timed $\omega$-word is undecidable.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting from the empty tape is undecidable for deterministic Turing machines](empty-tape-halting-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. Immediately after Theorem 7 it states, "As a direct corollary, emptiness problem of one-clock alternating Büchi automata is undecidable as well."

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: Section 6's timed-$\omega$-word and Büchi conventions, Theorem 7, Definition 14, and Lemmas 12 and 13.
