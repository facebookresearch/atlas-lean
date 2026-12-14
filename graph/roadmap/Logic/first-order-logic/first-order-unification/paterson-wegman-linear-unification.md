# Paterson–Wegman linear-time unification

Syntactic unification of two first-order terms, represented as directed acyclic graphs, can be decided and a most general unifier computed in time linear in the size of the input.

**Theorem (Paterson and Wegman, 1978).** Given two first-order terms $s, t$ over a finite signature, represented by a directed acyclic graph with $n$ nodes and edges in which shared subterms may be represented once, there is an algorithm that decides whether $s$ and $t$ have a unifier and, if so, outputs a most general unifier represented as a directed acyclic graph, in time $O(n)$ on a random-access machine with unit-cost operations.

## Expansion

The algorithm maintains equivalence classes of nodes that must be unified, processing a class only after all classes whose nodes point to it from above have been processed, so that each node is merged once; a cycle discovered during this top-down traversal signals failure of the occurs check. Function symbols in a class are compared, and their children are linked into the class of the corresponding positions. Each edge is traversed a constant number of times, giving linear time.

Key unstated prerequisites needed before this node is ready for formalization:

- Directed acyclic graph representations of terms and substitutions with sharing
- Characterization of unifiability by consistent, acyclic equivalence relations on term nodes

## Depends on

- [Most general unifier](is-mgu.md)

## Proof depends on

- [Martelli–Montanari unification](unify.md)

## Sources

- M. S. Paterson and M. N. Wegman, "Linear unification", Journal of Computer and System Sciences 16(2) (1978), 158–167, [doi:10.1016/0022-0000(78)90043-0](https://doi.org/10.1016/0022-0000%2878%2990043-0) (main theorem).
