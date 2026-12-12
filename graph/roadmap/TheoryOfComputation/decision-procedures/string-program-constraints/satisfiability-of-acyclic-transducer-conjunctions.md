# PSPACE-completeness of acyclic transducer conjunctions

Satisfiability of acyclic conjunctions of regular-membership and binary transducer atoms is PSPACE-complete. The input gives the finite automata for the memberships and the finite transducers for the binary relations. The undirected graph on variables, with one edge occurrence per binary atom, must be a forest: neither loops nor parallel edges are allowed. There is no test on the parentheses of the input. The decision is whether one assignment of finite words satisfies the whole conjunction.

## Depends on

- [Forest conjunctions of binary transducer atoms](forest-conjunctions-of-binary-transducer-atoms.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Rebracketing a forest of transducer atoms](rebracketing-a-forest-of-transducer-atoms.md)
- [Polynomial translation of acyclic conjunctions to alternating transducers](translating-acyclic-conjunctions-to-alternating-transducers.md)
- [The emptiness bound for succinct alternating automata](space-bound-for-succinct-automata-emptiness.md)
- [PSPACE-hardness for a path of identity transducers](identity-path-constraints-are-pspace-hard.md)

## Sources

- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §3.2, Proposition 2 (satisfiability).
- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), Definition 3.1 and Corollary 5.4 (single-shared-variable condition and upper bound, here for positive conjunctions).
- P. Barceló, D. Figueira and L. Libkin, [“Graph logics with rational relations”](https://doi.org/10.2168/LMCS-9(3:1)2013), *Logical Methods in Computer Science* 9(3:1), 2013, [full text](https://arxiv.org/abs/1304.4150v2), §6.2, proof of Theorem 6.7 (identity-path lower bound).
