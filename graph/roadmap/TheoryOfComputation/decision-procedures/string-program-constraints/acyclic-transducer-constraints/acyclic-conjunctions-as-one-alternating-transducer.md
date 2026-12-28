# Acyclic transducer conjunctions as one alternating transducer

There is a polynomial-time algorithm that turns every acyclic conjunction $\varphi$ of regular-membership atoms and transducer atoms, in the sense of [acyclic transducer constraints](../acyclic-transducer-constraints-are-pspace-complete.md), into an alternating finite automaton over tuples of letters and $\varepsilon$ symbols, one track for each variable of $\varphi$, whose language is nonempty if and only if $\varphi$ is satisfiable.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the statement against Theorem 5.3 and Corollary 5.4 of the paper cited below, with its Definition 3.1 of acyclic formulae and the way it counts the size of the input. It then gives pages to the steps of the construction in Section 5.1:

- the translation of one atom into an alternating transducer (Lemma 4.3);
- the alignment of the tracks of two conjuncts on the one variable that they share, with self-loops on $\varepsilon$ symbols that are distinct for the two conjuncts;
- the intersection of the aligned transducers, and the order in which a forest of atoms is combined.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, "String constraints with concatenation and transducers solved efficiently", Proceedings of the ACM on Programming Languages 2 (POPL), Article 4, 2018, doi:[10.1145/3158092](https://doi.org/10.1145/3158092); technical report arXiv:2010.15975v1, <https://arxiv.org/abs/2010.15975v1>: Definition 3.1, Lemma 4.3, Section 5.1 (Example 5.2), Theorem 5.3 and Corollary 5.4 (not read; unverified).
