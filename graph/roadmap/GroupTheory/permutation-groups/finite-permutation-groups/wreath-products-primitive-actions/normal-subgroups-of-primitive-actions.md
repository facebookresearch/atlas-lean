# Normal subgroups of a primitive action

Let $G$ [act primitively](primitive-action.md) on $X$. If a [normal subgroup](../../../group-basics/normal-subgroup.md) $N$ of $G$ moves even one point of $X$, then for every $x,y\in X$ there is an element of $N$ carrying $x$ to $y$. In other words, each normal subgroup either fixes every point or is transitive.

## Remarks

For a faithful action, only the identity element fixes every point. In that case every nonidentity normal subgroup is transitive; see J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01 (2025), Chapter 4, Exercise 4-14, p. 74.

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.2, Proposition 2.1.4, p. 44.
- The mathlib Community, *mathlib4* at the pinned revision: [`MulAction.IsPreprimitive.isQuasiPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L287 "MulAction.IsPreprimitive.isQuasiPreprimitive").
