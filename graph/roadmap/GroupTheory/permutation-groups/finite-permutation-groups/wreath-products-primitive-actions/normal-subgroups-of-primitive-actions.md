# Normal subgroups of a preprimitive action

Let a group $G$ act on a set $X$, possibly empty or a singleton. Suppose the action is [transitive](../../group-actions/transitive-action.md) and every subset of $X$ whose translates are pairwise equal or disjoint is either all of $X$ or has at most one element. If some element of a [normal subgroup](../../../group-basics/normal-subgroup.md) $N$ moves a point of $X$, then for every $x,y\in X$ some element of $N$ sends $x$ to $y$.

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.2, Proposition 2.1.4, p. 44 (with the convention on p. 43 that the set has at least two points).
- The mathlib Community, *mathlib4* at the pinned revision: [`MulAction.IsPreprimitive.isQuasiPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L287 "MulAction.IsPreprimitive.isQuasiPreprimitive").
