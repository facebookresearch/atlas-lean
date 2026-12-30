# Acyclic transducer conjunctions as one alternating transducer

There is a polynomial-time algorithm that turns every acyclic conjunction $\varphi$ of regular-membership atoms and transducer atoms, in the sense of [acyclic transducer constraints](../acyclic-transducer-constraints-are-pspace-complete.md), into an alternating finite automaton over tuples of letters and $\varepsilon$ symbols, one track for each variable of $\varphi$, whose language is nonempty if and only if $\varphi$ is satisfiable.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)
- [Alternating automata on finite words](../../../omega-automata-and-games/alternating-automata/alternating-automata-on-finite-words.md)

## Proof depends on

The proof uses only tuples in which exactly one track has a letter and all others have $\varepsilon$, so that the alphabet has polynomial size. If there are no variables or no letters, the alphabet consists of the one tuple with $\varepsilon$ in every track.

- [String constraint atoms as finite automata on interleavings](atoms-as-automata-on-interleavings.md), for one automaton for each atom
- [A common interleaving along a forest](common-interleaving-along-a-forest.md), for a word that all these automata accept, from a solution of $\varphi$
- [An alternating automaton for the intersection of nondeterministic automata](../../../omega-automata-and-games/alternating-automata/intersection-of-nondeterministic-automata.md)

## Expansion

The steps of the proof have pages of their own. It remains to compare the statement with Theorem 5.3 and Corollary 5.4 of the paper cited below, with its Definition 3.1 of acyclic formulae and the way it counts the size of the input, and the proof with the construction in its Section 5.1, which aligns the tracks of two conjuncts on their shared variable by self-loops on $\varepsilon$ symbols.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, "String constraints with concatenation and transducers solved efficiently", Proceedings of the ACM on Programming Languages 2 (POPL), Article 4, 2018, doi:[10.1145/3158092](https://doi.org/10.1145/3158092); technical report arXiv:2010.15975v1, <https://arxiv.org/abs/2010.15975v1>: Definition 3.1, Lemma 4.3, Section 5.1 (Example 5.2), Theorem 5.3 and Corollary 5.4 (not read; unverified).

The proof by interleavings is derived here.
