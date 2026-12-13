# Synchronizing solution tuples along a forest

This node covers the product construction behind the acyclic bounds. In Barceló, Figueira and Libkin's setting, an $m$-ary recognizable relation is given by a finite union of products of regular languages presented by NFAs. On pairs of coordinates chosen along a forest, one fixed binary rational relation is tested. Lemma 6.8 constructs an $m$-tape automaton for the tuples satisfying these tests and belonging to the recognizable relation.

## Expansion

Separate the product states from the proof that accepting runs on incident tapes can be synchronized. For transducers with different relations, break down the two cases of the synchronization in Abdulla et al.: agreement on one shared word, or independent runs when there is no common variable. Record the size of the state descriptions and the accepting-run bound needed for a short tuple. Distinguish the fixed relation of Lemma 6.8 from the individual transducer atoms of Lin and Barceló, and their concatenation-free straight-line construction from the bound for acyclic conjunctions.

## Depends on

- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

- [Synchronizing two finite transducers on at most one shared variable](synchronizing-two-finite-transducers.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, [“Graph logics with rational relations”](https://doi.org/10.2168/LMCS-9(3:1)2013), *Logical Methods in Computer Science* 9(3:1), 2013, [full text](https://arxiv.org/abs/1304.4150v2), §6.2, Lemma 6.8 and the proof of Theorem 6.7 (recognizable input, copies of a fixed relation and polynomial-size state descriptions).
- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §§3.2 and 5.1.3, Propositions 2 and 14.
- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, [“Chain-free string constraints”](https://doi.org/10.1007/978-3-030-31784-3_16), ATVA 2019, pp. 277–293, [extended report](https://arxiv.org/abs/2307.03970v1), §8, “Transducer constraints”.
