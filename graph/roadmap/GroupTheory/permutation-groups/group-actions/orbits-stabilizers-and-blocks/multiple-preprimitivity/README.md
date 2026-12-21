# Multiple preprimitivity

Let $G$ be a group acting on $X$, and $n$ a natural number. The action is $n$-preprimitive when (1) a single group element can send any ordered $n$-tuple of distinct points to any other such tuple, coordinate by coordinate, and (2) for every finite $S\subseteq X$ with $|S|+1=n$, the subgroup fixing $S$ pointwise acts preprimitively on $X\setminus S$. In (2), any point of the complement can be sent to any other, and a block (a subset whose distinct translates are disjoint) is the entire complement or has at most one point. Neither condition demands that the tuples or subsets it quantifies over exist.

## Idea

At order two the first condition moves any ordered pair of distinct points to any other. The second freezes one point and asks whether its stabilizer acts preprimitively on the other points.

Source: Mathlib, [`MulAction.IsMultiplyPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultiplePrimitivity.lean#L97 "MulAction.IsMultiplyPreprimitive").

## Statements

- [The two conditions for multiple preprimitivity](successive-fixing.md)
- [At order one the condition is ordinary preprimitivity](order-one.md) — specializes the definition to the case in which no point is fixed in advance.
