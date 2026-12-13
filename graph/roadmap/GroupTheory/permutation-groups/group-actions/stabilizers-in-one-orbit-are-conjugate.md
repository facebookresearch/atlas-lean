# Stabilizers of points in one orbit are conjugate

Let a group $G$ [act](group-action.md) on a set $X$, let $x \in X$ and let $g \in G$. Then the [stabilizer](stabilizer-group-action.md) of $g \cdot x$ is the conjugate of the stabilizer of $x$ by $g$:

$$
G_{g \cdot x} = g\, G_x\, g^{-1} = \{g h g^{-1} : h \in G_x\}.
$$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Lemma 4.4, p. 59.
- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Theorem 3.16(b), p. 12.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.stabilizer_smul_eq_stabilizer_map_conj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Basic.lean#L263 "MulAction.stabilizer_smul_eq_stabilizer_map_conj"), in `Mathlib.GroupTheory.GroupAction.Basic`.
