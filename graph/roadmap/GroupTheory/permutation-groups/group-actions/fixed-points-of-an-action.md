# Fixed points of an action

Let a monoid $M$, for instance a group $G$, [act](group-action.md) on a set $X$. A point $x \in X$ is a *fixed point* of the action if $m \cdot x = x$ for every $m \in M$. The set of fixed points is written

$$
X^M = \{x \in X : m \cdot x = x \text{ for all } m \in M\}.
$$

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Definition 3.1, p. 10, for a group acting on a set.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 5, Lemma 5.1, p. 78, for the notation $X^H$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.fixedPoints`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Defs.lean#L115 "MulAction.fixedPoints"), in `Mathlib.GroupTheory.GroupAction.Defs`, for actions of a monoid.
