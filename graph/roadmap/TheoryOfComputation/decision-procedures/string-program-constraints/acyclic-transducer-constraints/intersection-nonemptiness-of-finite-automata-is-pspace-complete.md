# Intersection nonemptiness of finite automata is PSPACE-complete

Given finite automata $A_1, \dots, A_m$ over a common finite alphabet, with $m$ part of the input, deciding whether $L(A_1) \cap \dots \cap L(A_m) \neq \emptyset$ is [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)-complete. The problem is PSPACE-hard already when every $A_i$ is deterministic, and it is in PSPACE also when the $A_i$ are nondeterministic.

## Depends on

- [The complexity class PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the two bounds, and the claim for deterministic automata, against Kozen's paper cited below, with an exact lemma and page. It then gives pages to:

- membership, by guessing a common word letter by letter while keeping one state of each automaton;
- hardness, by automata that together check the successive configurations of a machine with a polynomial space bound.

## Sources

- D. Kozen, "Lower bounds for natural proof systems", 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 254–266, doi:[10.1109/SFCS.1977.16](https://doi.org/10.1109/SFCS.1977.16) (not read; unverified).
- A. W. Lin and P. Barceló, "String solving with word equations and transducers: towards a logic for analysing mutation XSS", POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641); full version arXiv:1511.01633v1, <https://arxiv.org/abs/1511.01633v1>, and P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", Logical Methods in Computer Science 9(3:1), 2013, doi:[10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9(3:1)2013); arXiv:1304.4150v2, <https://arxiv.org/abs/1304.4150v2>, which cite it for the lower bound (not read; unverified).
