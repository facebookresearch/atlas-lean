# Removing earlier contributions from a family

Let $I$ be a preorder with finite enumerations of its lower rays. Let $A$ be a generalized Boolean algebra, a distributive lattice with bottom and relative complements. For $a,b\in A$, write $a\setminus b$ for the complement of $a\wedge b$ in the interval from bottom to $a$. For a family $f:I\to A$, its disjoint refinement at $i\in I$ is $f(i)\setminus\bigvee_{j<i} f(j)$: the join ranges over strict predecessors and is bottom when there are none.

## Idea

For sets, remove from the current set everything already seen at a strictly earlier index; incomparable indices are not inspected.

## Statements

- [Removing earlier contributions from a family (`disjointed`)](removing-earlier-contributions-from-a-family.md).
