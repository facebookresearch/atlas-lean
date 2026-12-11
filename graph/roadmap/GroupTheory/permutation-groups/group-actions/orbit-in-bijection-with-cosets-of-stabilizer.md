# An orbit is in bijection with the cosets of the stabilizer

Let a group $G$ [act](group-action.md) on a set $X$ and let $x \in X$. Then $g \cdot x \mapsto gG_x$ is a well-defined bijection from the [orbit](orbit.md) $G \cdot x$ onto the set $G/G_x$ of left cosets of the [stabilizer](stabilizer-group-action.md) $G_x$. No finiteness is assumed.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Proposition 4.7 and Corollary 4.8.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.orbitEquivQuotientStabilizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L169 "MulAction.orbitEquivQuotientStabilizer"), in `Mathlib.GroupTheory.GroupAction.Quotient`.
