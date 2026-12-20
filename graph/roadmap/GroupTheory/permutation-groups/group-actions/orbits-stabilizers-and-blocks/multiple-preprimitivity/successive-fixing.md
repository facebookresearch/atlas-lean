# The two conditions for multiple preprimitivity

Let $G$ be a group acting on $X$, and $n$ a natural number. The action is $n$-preprimitive when (1) a single group element can send any ordered $n$-tuple of distinct points to any other such tuple, coordinate by coordinate, and (2) for every finite $S\subseteq X$ with $|S|+1=n$, the subgroup fixing $S$ pointwise acts preprimitively on $X\setminus S$. In (2), any point of the complement can be sent to any other, and a block (a subset whose distinct translates are disjoint) is the entire complement or has at most one point. Neither condition demands that the tuples or subsets it quantifies over exist.

Source: Mathlib, [`MulAction.IsMultiplyPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultiplePrimitivity.lean#L97 "MulAction.IsMultiplyPreprimitive").
