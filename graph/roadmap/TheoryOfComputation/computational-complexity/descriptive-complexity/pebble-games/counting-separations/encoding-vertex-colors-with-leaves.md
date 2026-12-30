# Encoding vertex colors with leaves in two bijective games

Let $A,B$ be nonempty finite simple undirected graphs of the same order $N$ with
each vertex assigned one color in $\{1,\ldots,t\}$. For each vertex of color $i$,
attach $i(N+1)$ new leaves adjacent only to that vertex, and then forget the colors.
Write $A^+,B^+$ for these uncolored graphs. For every integer $k\ge3$:

- If II wins the ordinary bijective $(k-1)$-pebble game on $A,B$, then II wins
  it on $A^+,B^+$.
- If I wins the weak bijective $k$-pebble game on $A,B$, then I wins it on
  $A^+,B^+$.

All games start empty. On the colored graphs each local test requires matching
colors; the announced bijection is not required in advance to preserve colors.

## Depends on

- [The counting (bijective) $k$-pebble game](../bijective-game.md)
- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md)

## Proof depends on

- [The plain $k$-pebble game](../plain-game.md): on the new graphs the only tests are equality and adjacency.

## Expansion

For ordinary play project each leaf to its original neighbor and retain repeated
labels. For weak play show how a degree mismatch can be tested even if the pair
with that mismatch must be marked for removal.

## Sources

For the separation, see M. Grohe and M. Otto, *Pebble Games and Linear Equations*,
arXiv:1204.1990v3, §5.2, Theorem 5.17(1).
