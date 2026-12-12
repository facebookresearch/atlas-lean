# Quasi-acyclic distributed automata are closed under union and intersection

A [distributed automaton](distributed-automata.md) is *quasi-acyclic* when its state diagram has no directed
cycles other than self-loops, as that page defines.

**Theorem (Kuusisto and Reiter).** The class of languages of pointed graphs recognized by
quasi-acyclic distributed automata is closed under union and intersection (Lemma 8).

The witness is the product construction for distributed automata, the analogue of the product
of finite automata on words: a state of the product is a pair of states, one of each factor,
each component moving as in its own automaton, and the accepting set is the union or the
intersection of the two accepting sets accordingly. A cycle in the state diagram of the product
would project to a cycle in each factor, so the product of two quasi-acyclic automata is again
quasi-acyclic.

## Depends on

- [Distributed automata](distributed-automata.md)

## Proof depends on

The product construction for distributed automata and the observation that it preserves
quasi-acyclicity, both of which the source states without further prerequisites.

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Section 6 of the version arXiv:1705.02609v2: Lemma 8 and the paragraph before it, with the definition of quasi-acyclicity at the start
  of that section.
