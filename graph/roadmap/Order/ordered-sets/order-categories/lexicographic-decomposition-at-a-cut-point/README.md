# Lexicographic decomposition at a cut point

Let $r$ be a decidable transitive relation on a type $A$, and fix $x\in A$. Assume inclusive trichotomy: for any $a,b\in A$, at least one of $r(a,b)$, $a=b$ or $r(b,a)$ holds. Split $A$ at $x$ into the elements $a$ satisfying $r(a,x)$ and their complement. The map from the tagged lexicographic sum of the two restricted relations to $(A,r)$ forgets the tag and is a relation isomorphism. Its inverse sends $a$ to the first summand if $r(a,x)$ holds and to the second otherwise.

## Idea

The partition is determined by the comparison with one point. Inside each side the old comparisons are retained.

## Statements

- [Lexicographic decomposition at a cut point (`RelIso.sumLexComplLeft`)](lexicographic-decomposition-at-a-cut-point.md).
