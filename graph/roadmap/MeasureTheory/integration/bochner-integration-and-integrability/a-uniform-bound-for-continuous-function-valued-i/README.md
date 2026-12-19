# A uniform bound for continuous-function-valued integrands

Let $Y$ be compact, $E$ a normed additive commutative group, and $f$ a map from a measured space into the continuous functions $Y→E$. Suppose a real function $b$ has finite integral of its norm and, for almost every $x$, $‖f(x)(y)‖≤b(x)$ for every $y∈Y$. Then the integral of the norm of $f$ is finite.

## Idea

The exceptional set is chosen before $y$: outside it, the bound holds simultaneously over the compact parameter space. It therefore bounds the supremum norm, not merely each coordinate separately.

## Statements

- [Pointwise control of the supremum norm](pointwise-control-of-the-supremum-norm.md) — `ContinuousMap.hasFiniteIntegral_of_bound`.

## In Mathlib

- [`Mathlib/MeasureTheory/SpecificCodomains/ContinuousMapZero`: the bound for continuous maps preserving zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/SpecificCodomains/ContinuousMapZero.lean#L36 "ContinuousMapZero.hasFiniteIntegral_of_bound")
