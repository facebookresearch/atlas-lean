/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-!
# The Gaussian tail bound of the parameter-free model rejection test

For the noise model `IsHadamardNoise` of
`Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants`:

* `gaussian_hadamard_tail`: the tail bound `P (‖C ∘ Z‖ ≥ x) ≤ (m + n) exp (−x² / (2σ²))` for the
  Hadamard product of a fixed matrix with a standard Gaussian matrix (Theorem 4.1); the hypotheses
  `htailA` and `htailb` of `pvalue_bound_of_tail` are its instances for `C` and for a one-column
  matrix.

## References

* H. A. Harrington, K. L. Ho and N. Meshkat, *A parameter-free model comparison test using
  differential algebra*, Complexity 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>;
  read as the preprint arXiv:1603.09730v1 (2016), Section 4; the published text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.ModelRejectionDifferentialInvariantsWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator
open Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

/-- **The Gaussian tail bound for a Hadamard product.** If `C` is a fixed `m × n` matrix with
`m, n ≥ 1` and `Z` has independent standard normal entries, then for every `x ≥ 0`
`P (‖C ∘ Z‖ ≥ x) ≤ (m + n) exp (−x² / (2σ²))`, where `‖·‖` is the operator `2`-norm and
`σ² = max (max_i ∑_j C_{ij}², max_j ∑_i C_{ij}²)` (`noiseScale C`; when `σ² = 0` the bound is
`m + n ≥ 1`).

Source: Harrington, Ho and Meshkat (2019), Theorem 4.1 (the matrix Gaussian series bound of Tropp,
*User-friendly tail bounds for sums of random matrices*, 2012, Section 4.3, equation (4.3), through
Corollary 4.2). The noise model of Section 4.1 states independent standard normal entries; only the
statement of Theorem 4.1 omits the independence, which is needed (for correlated entries the bound
can fail) and is part of `IsStdGaussianMatrix`. -/
theorem_wanted gaussian_hadamard_tail {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Matrix (Fin m) (Fin n) ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (hZ : IsStdGaussianMatrix P Z)
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ ‖C ⊙ Z ω‖} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(x ^ 2) / (2 * noiseScale C)))

end WantedExt.Biology.Dynamics.ModelRejectionDifferentialInvariantsWanted
