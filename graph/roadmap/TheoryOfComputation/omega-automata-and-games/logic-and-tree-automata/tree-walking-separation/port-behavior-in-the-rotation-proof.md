# Port behavior in the pattern proof of rotation

Bojańczyk and Colcombet compare binary patterns by how a fixed deterministic tree-walking automaton crosses their ports. A pattern is a binary tree with blank labels and distinguished leaf ports, all left children; the root is also a port. Its transition relation records which pairs of ports and states can be joined by a run with no intervening visit to a port. In this test the ports are treated as nonleaf left children. Equal transition relations define pattern equivalence.

The proof builds a binary pattern $\Delta_2$ and compares the two patterns formed by inserting another $\Delta_2$ into its first or its second port. An expansion should separate the construction of $\Delta_2$ from the comparison of its two composites (Bojańczyk–Colcombet, §§3–4, Lemma 18). It should also account for the passage to tests by arbitrary outer contexts and ground fillings: Bojańczyk's footnote to the rotation lemma uses a unary pattern with its port a left child, not a general identification of the two notions of equivalence.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Ranked tree terms and their ports](ranked-tree-terms-with-ports.md)
- [Equivalence of terms in a tree language](tree-language-term-equivalence.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk and T. Colcombet, [“Tree-walking automata cannot be determinized”](https://doi.org/10.1016/j.tcs.2005.10.031), *Theoretical Computer Science* 350 (2006), 164–173; [authors' text](https://www.irif.fr/~colcombe/Publications/TCS06-bojanczyk-colcombet.pdf), §2, Definition 3 and Fact 4; §§3–4, especially Lemma 18.
- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), Lemma 3.2, footnote 1.
