# Synchronizing the transducers of an acyclic conjunction

There are a polynomial $p$ and an algorithm, running in time $2^{p(|\varphi|)}$, that turns every acyclic conjunction $\varphi$ of regular-membership atoms and transducer atoms, in the sense of [acyclic transducer constraints](../acyclic-transducer-constraints-are-pspace-complete.md), into a multi-tape automaton, one tape for each variable of $\varphi$, with at most $2^{p(|\varphi|)}$ states, that accepts exactly the tuples of words forming the solutions of $\varphi$. Each of its states is described by data of size polynomial in $|\varphi|$; the automaton synchronizes the transducers along the forest formed by the transducer atoms.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the statement against Lemma 6.8 of the first paper cited below and Proposition 14 of the second: the bounds on the time and on the number of states, and whether the transducers and the variables are part of the input there. It then gives pages to the automaton for one transducer atom and to the step that joins it to the automaton of a subtree at their shared variable.

## Sources

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", Logical Methods in Computer Science 9(3:1), 2013, doi:[10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9(3:1)2013); arXiv:1304.4150v2, <https://arxiv.org/abs/1304.4150v2>: Lemma 6.8 with the proof of Theorem 6.7 (not read; unverified).
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>: Section 5.1.3, Proposition 14, which restates it for several tracks (not read; unverified).
