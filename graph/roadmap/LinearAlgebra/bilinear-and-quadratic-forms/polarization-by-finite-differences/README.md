# Polarization by finite differences

For a function $f$ between additive commutative groups, its polarization at $x,y$ is $f(x+y)-f(x)-f(y)$.

## Idea

For the square function in a commutative ring this difference is $2xy$. Thus polarization isolates a mixed term without needing division by two.

## Statements

- [The interaction term of an additive increment](the-interaction-term-of-an-additive-increment.md)

## In Mathlib

- [`QuadraticMap.toBilin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/QuadraticForm/Basis.lean#L88 "QuadraticMap.toBilin"): a basis with a linearly ordered index set gives a triangular bilinear map whose diagonal recovers the original quadratic map.
