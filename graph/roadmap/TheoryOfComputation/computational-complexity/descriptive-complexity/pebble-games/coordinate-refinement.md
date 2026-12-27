# Coordinatewise $k$-dimensional Weisfeiler–Leman refinement

Fix an integer $k\ge 1$ and two disjoint finite structures of the same relational signature
on nonempty domains $A,B$. Color $A^k\cup B^k$ together. Initially, tuples have the same color
precisely when matching their corresponding entries gives a local isomorphism.

In a round, split each old color class by the following counts. For each coordinate
$j\in\{1,\ldots,k\}$ and each old color $c$, count the tuples of color $c$ in the same
structure that differ from the given tuple only at coordinate $j$. Keep two tuples together
exactly when all these counts agree.

Stop when the partition no longer changes. The test distinguishes the structures if some
final color occurs on different numbers of tuples in $A^k$ and $B^k$.

## Depends on

- [Finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)
- [The plain $k$-pebble game](plain-game.md)

## Proof depends on

None.

## Related topics

- [Tuple coloring by a multiset of whole replacement vectors](../../../complexity-classes/weisfeiler-leman-complexity/tuple-color-2.md)
- [Weisfeiler–Leman equivalence with the vertex test at dimension one](../../../complexity-classes/weisfeiler-leman-complexity/equivalent.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §2, pp. 5–6, algorithm preceding Theorem 2.4; §1, p. 2, footnote 1 on dimension conventions.
