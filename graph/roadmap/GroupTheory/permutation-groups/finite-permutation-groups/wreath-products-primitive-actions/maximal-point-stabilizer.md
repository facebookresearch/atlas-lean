# Primitivity is equivalent to maximality of a point stabilizer

Let $G$ [act transitively](../../group-actions/transitive-action.md) on a set $X$ with at least two points, and fix $x\in X$. The action is [primitive](primitive-action.md) if and only if the [point stabilizer](../../group-actions/stabilizer-group-action.md) $G_x=\{g\in G:g\cdot x=x\}$ is a maximal proper subgroup of $G$: there is no subgroup strictly between $G_x$ and $G$.

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.1, Theorem 2.1.1(a), p. 42 (the action on cosets of a point stabilizer); §2.1.2, Proposition 2.1.3, pp. 43–44 (the criterion for this action).
- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01 (2025), Chapter 4, Theorem 4.45, p. 73 (finite-group case; hypotheses on p. 72).
- The mathlib Community, *mathlib4* at the pinned revision: [`MulAction.isCoatom_stabilizer_iff_preprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L263 "MulAction.isCoatom_stabilizer_iff_preprimitive").
