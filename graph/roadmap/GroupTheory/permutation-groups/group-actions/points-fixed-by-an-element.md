# Points fixed by one element under an action

Let a monoid $M$, for instance a group $G$, [act](group-action.md) on a set $X$, and let $m \in M$. The set of points of $X$ fixed by $m$ is

$$
\operatorname{Fix}_m(X) = \{x \in X : m \cdot x = x\}.
$$

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 3.29 and the paragraph after it, p. 17, where the notation is introduced for a finite group acting on a finite set.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.fixedBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Defs.lean#L121 "MulAction.fixedBy"), in `Mathlib.GroupTheory.GroupAction.Defs`, for actions of a monoid.
