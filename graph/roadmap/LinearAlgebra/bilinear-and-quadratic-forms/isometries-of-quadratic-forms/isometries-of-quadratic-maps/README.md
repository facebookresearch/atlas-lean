# Isometries of quadratic maps

Let $Q_1:M_1\to N$ and $Q_2:M_2\to N$ be quadratic maps of modules over a commutative semiring $R$. An isometry from $Q_1$ to $Q_2$ is an $R$-linear map $f:M_1\to M_2$ such that $Q_2(f(x))=Q_1(x)$ for every $x\in M_1$.

## Idea

The definition compares values in a common target; it does not require a bijection. For zero quadratic maps, every linear map satisfies the value condition.

## Statements

- [Linear maps preserving quadratic values](linear-maps-preserving-quadratic-values.md)

## In Mathlib

- [`QuadraticMap.IsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/QuadraticForm/IsometryEquiv.lean#L39 "QuadraticMap.IsometryEquiv"): the bijective version is a linear equivalence preserving the same quadratic values.
