# Covariance bilinear forms

Let $μ$ be a finite Borel measure on a real Hilbert space. Assume the identity map $u↦u$ is square-integrable: it is almost everywhere strongly measurable under $μ$, and the nonnegative integral of $‖u‖^2$ is finite. For vectors $x,y$, the covariance form evaluated on $x,y$ is the covariance of the real functions $u↦\langle x,u\rangle$ and $u↦\langle y,u\rangle$. Each centring constant is the integral of its function against $μ$, without division by the total mass.

## Idea

Choosing coordinate directions retrieves the entries of the covariance matrix. Varying the directions probes the same covariance structure without a fixed basis.

## Statements

- [Evaluating the covariance form on two vectors](evaluating-the-covariance-form-on-two-vectors.md) (`ProbabilityTheory.covarianceBilin_apply_eq_cov`)

## In Mathlib

- [`ProbabilityTheory.covarianceBilinDual_eq_covariance`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/CovarianceBilinDual.lean#L350 "ProbabilityTheory.covarianceBilinDual_eq_covariance"): The covariance expressed using two continuous linear functionals.
