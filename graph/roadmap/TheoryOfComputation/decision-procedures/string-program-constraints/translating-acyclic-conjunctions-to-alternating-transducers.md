# Polynomial translation of acyclic conjunctions to alternating transducers

Given a parenthesized conjunction of regular-membership atoms and binary rational atoms satisfying the one-shared-variable test at every conjunction on variables $\bar x$, one can construct in polynomial time an equisatisfiable rational constraint $A(\bar x)$ represented by a succinct alternating finite transducer. The input automata and transducers are part of the formula. All membership atoms here are positive: the exception in Theorem 5.3 for a negated regular constraint represented by a non-normalized succinct automaton does not arise.

## Depends on

- [Acyclic parenthesized conjunctions of binary transducer atoms](acyclic-binary-transducer-conjunctions.md)
- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)

## Proof depends on

- [Conjoining alternating transducers on at most one shared variable](conjoining-alternating-transducers.md)

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §5, Theorem 5.3 (positive conjunctive case), with the inductive construction and Lemma 5.1.
