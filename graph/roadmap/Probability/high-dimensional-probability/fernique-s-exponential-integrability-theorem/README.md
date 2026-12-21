# Fernique's exponential integrability theorem

For a Gaussian measure on a second-countable real Banach space equipped with its Borel sigma-algebra, some $C>0$ makes $x\mapsto\exp(C\lVert x\rVert^2)$ integrable.

## Idea

Only a sufficiently small positive coefficient is asserted; integrability for every positive coefficient would already fail for a nondegenerate real Gaussian.

## Statements

- [An exponential moment of the squared norm](an-exponential-moment-of-the-squared-norm.md) (`ProbabilityTheory.IsGaussian.exists_integrable_exp_sq`)

## In Mathlib

- [`ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Fernique.lean#L592 "ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self"): Exponential integrability obtained from a rotation-invariance hypothesis.
