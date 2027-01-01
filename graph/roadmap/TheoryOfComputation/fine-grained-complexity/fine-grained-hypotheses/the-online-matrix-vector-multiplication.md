# The online matrix-vector multiplication conjecture

**OMv conjecture.** For every constant $\varepsilon > 0$, no algorithm solves the [online Boolean matrix-vector multiplication problem](online-boolean-matrix-vector-multiplication-problem.md) (OMv) in time $O(n^{3 - \varepsilon})$ with error probability at most $1/3$, where the time is the total time for preprocessing and all $n$ rounds in the [word-RAM model](the-word-ram-model.md).

This is an open hypothesis. It can be argued to follow from the combinatorial Boolean matrix multiplication conjecture when "combinatorial" is read as "not Strassen-like". Under the OMv conjecture, many [dynamic graph problems](dynamic-graph-problems.md) have tight polynomial lower bounds on their update and query times.

## Depends on

- [Online Boolean matrix-vector multiplication problem (OMv)](online-boolean-matrix-vector-multiplication-problem.md)
- [The word-RAM model](the-word-ram-model.md)

## Background

- [Fine-grained reductions](fine-grained-reductions.md)
- [The 3SUM, APSP and Orthogonal Vectors hypotheses](the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)

## Sources

- M. Henzinger, S. Krinninger, D. Nanongkai and T. Saranurak, "Unifying and strengthening hardness for dynamic problems via the online matrix-vector multiplication conjecture", *Proceedings of the 47th ACM STOC*, 2015, arXiv:1511.06773, <https://arxiv.org/abs/1511.06773>, Section 1: Conjecture 1.1 (the OMv conjecture), and the relation to the combinatorial BMM conjecture.
