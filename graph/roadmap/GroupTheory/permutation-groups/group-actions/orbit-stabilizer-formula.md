# Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer

Let a group $G$ [act](group-action.md) on a set $X$ and let $x \in X$. Then the [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) $[G : G_x]$ of the [stabilizer](stabilizer-group-action.md) $G_x$ equals the number of elements of the [orbit](orbit.md) $G \cdot x$. Both numbers follow the convention that an infinite count is $0$: the index is $0$ when $G_x$ has infinitely many left cosets, and the number of elements of an infinite orbit is $0$. So a finite orbit has exactly $[G : G_x]$ elements, and the orbit is infinite exactly when $G_x$ has infinite index. No finiteness of $G$ or $X$ is assumed.

## Remarks

The source's claims beyond the statement above. For an infinite orbit, both sources assert that the orbit and the set of left cosets of $G_x$ have the same cardinality; that is the page [An orbit is in bijection with the cosets of the stabilizer](orbit-in-bijection-with-cosets-of-stabilizer.md).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Corollary 4.8, equation (19), p. 61.
- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 3.16(c), equation (3.1), p. 12, which names it the orbit-stabilizer formula.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.index_stabilizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L949 "MulAction.index_stabilizer"), in `Mathlib.GroupTheory.Index`.
