# A faithful action sends different group elements to different permutations

Let a group $G$ act [faithfully](faithful-action.md) on a set $X$. Then the map from $G$ to the [symmetric group](../../automorphisms/automorphism-groups/symmetric-group.md) $\operatorname{Sym}(X)$ that sends $g \in G$ to the permutation $x \mapsto g \cdot x$ of $X$ is injective. This map is the [homomorphism $G \to \operatorname{Sym}(X)$ of the action](action-as-homomorphism-to-symmetric-group.md).

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), the paragraph after Example 2.21, p. 9.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Definition 4.1 and equation (18), p. 57.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.toPerm_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Basic.lean#L45 "MulAction.toPerm_injective"), in `Mathlib.Algebra.Group.Action.Basic`.
