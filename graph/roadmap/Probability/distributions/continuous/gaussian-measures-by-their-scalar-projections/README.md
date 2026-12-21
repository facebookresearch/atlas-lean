# Gaussian measures by their scalar projections

Let $μ$ be a measure on a real module equipped with a topology and a measurable structure. It is Gaussian if for every continuous real linear functional $L$, its pushforward along $L$ equals the real Gaussian law with mean $\int L\,dμ$ and variance parameter $\max(\operatorname{Var}_μ(L),0)$, the nonnegative-real conversion of the real variance of $L$ under $μ$. This includes zero variance.

## Idea

Individual projections are easy to test. Requiring this for every linear combination of coordinates, rather than just the coordinates separately, also constrains their dependence.

## Statements

- [Testing a measure with continuous linear functionals](testing-a-measure-with-continuous-linear-functio.md) (`ProbabilityTheory.IsGaussian`)

## In Mathlib

- [`ProbabilityTheory.IsGaussian.charFunDual_eq'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/CharFun.lean#L57 "ProbabilityTheory.IsGaussian.charFunDual_eq'"): The characteristic functional of a Gaussian measure.
