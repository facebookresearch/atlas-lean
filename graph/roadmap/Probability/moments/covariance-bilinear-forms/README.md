# Covariance bilinear forms

For a finite Borel measure on a real Hilbert space with square-integrable identity map, the covariance form on two vectors $x,y$ equals the covariance of the two real functions $u\mapsto\langle x,u\rangle$ and $u\mapsto\langle y,u\rangle$. For this finite measure the centring constants are the integrals of those functions against the measure itself, without division by its total mass.

## Idea

Choosing coordinate directions retrieves the entries of the covariance matrix. Varying the directions probes the same covariance structure without a fixed basis.

## Statements

- [Evaluating the covariance form on two vectors](evaluating-the-covariance-form-on-two-vectors.md) (`ProbabilityTheory.covarianceBilin_apply_eq_cov`)

## In Mathlib

- [`ProbabilityTheory.covarianceBilinDual_eq_covariance`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/CovarianceBilinDual.lean#L350 "ProbabilityTheory.covarianceBilinDual_eq_covariance"): The covariance expressed using two continuous linear functionals.
