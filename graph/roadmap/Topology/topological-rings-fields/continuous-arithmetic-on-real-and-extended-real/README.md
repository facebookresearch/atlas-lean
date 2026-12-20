# Continuous arithmetic on real and extended real numbers

For the usual uniformities on $\mathbb R$ and $\mathbb R^2$, the function $(x,y)\mapsto x+y$ is uniformly continuous. Thus for every tolerance on the sum one can choose a single input tolerance, valid for all pairs, in both coordinates.

## Idea

An error in either coordinate contributes at most its magnitude to the error in the sum. The same estimate works far from the origin because it involves differences rather than the sizes of the summands.

## Statements

- [Uniform continuity of addition on the reals (`Real.uniformContinuous_add`)](uniform-continuity-of-addition-on-the-reals.md)

## In Mathlib

- [Continuity of addition on the extended nonnegative reals, including infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Real.lean#L118 "ENNReal.instContinuousAdd")
