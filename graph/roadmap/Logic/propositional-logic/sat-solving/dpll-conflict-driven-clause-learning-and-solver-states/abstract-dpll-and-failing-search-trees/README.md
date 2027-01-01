# Abstract DPLL and failing search trees

In [Abstract DPLL with learning](../abstract-dpll-with-learning.md), the [decision level](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/decision-level-at.md) of a trail entry counts decisions up to and including that entry. Each decision starts a new level, and a state with $k$ decisions is at level $k$ (Nieuwenhuis, Oliveras and Tinelli, Section 2.3, after Definition 2.1).

[Chronological backtracking](backtrack-2.md) is a Backjump at the last decision with the [clause of negated decisions](../../../dpll-algorithm/abstract-dpll-states-and-decision-levels/decision-clause.md). Learn models conflict-driven clause learning, typically applied to the backjump clause right after Backjump. Forget models lemma deletion, and Restart models solver restarts.

- [Failing DPLL search trees give tree-like resolution refutations](failing-dpll-search-trees-give-tree-like.md)
- [Finite reachability in Abstract DPLL](reachable.md)
- [Trivial derivation](reachable-initial.md)
- [Extend a finite derivation](tail.md)
- [Chronological backtracking at a reachable conflict](backtrack.md)
- [Infinite Abstract DPLL derivation](infinite-derivation.md)
- [Construct an infinite derivation](of-steps.md)
- [First state of an infinite derivation](initial-eq.md)
- [Step of an infinite derivation](step.md)
- [Final state for Basic DPLL](basic-final.md)
- [Test for Basic DPLL finality](basic-final-iff-forall-not-step.md)
- [Chronological backtracking as a Backjump](backtrack-2.md)
- [Failing DPLL search subtree](failing-dplltree.md)
