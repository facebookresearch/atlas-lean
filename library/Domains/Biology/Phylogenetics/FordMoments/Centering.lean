/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordMoments.Insertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered tests for the Ford growth process

Center at the affine parts of the two means, not the actual expectations. The centered
second moments then have linear recursions with no products of error terms. Subtract the
corresponding affine parts of the variances and covariance in the tests themselves.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for
  the Ford model", Theoretical Population Biology 149 (2023), 27–38,
  <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
  Proposition 4.2, Theorems 4.5–4.6 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.FordMoments

open FordAlphaModel

/-- The common constant in the affine parts of the two means. -/
def offset (α : ℝ) : ℝ := α / (2 * (3 - 2 * α))

/-- Constant term in the affine approximation to the pitchfork variance. -/
def pitchOffset (α : ℝ) : ℝ :=
  3 * α * (1 - α) * (1 - 2 * α) * (5 - 3 * α) /
    (4 * (3 - 2 * α) ^ 2 * (5 - 4 * α) * (7 - 4 * α))

/-- Cherry count minus the affine part of its mean. -/
def cherryTest (α n : ℝ) (_a c : ℝ) := c - (fordMu α * n + offset α)

/-- Pitchfork count minus the affine part of its mean. -/
def pitchTest (α n : ℝ) (a _c : ℝ) := a - (fordNu α * n + offset α)

/-- Squared centered cherry count less the predicted affine variance. -/
def ccTest (α n a c : ℝ) := cherryTest α n a c ^ 2 - fordSigSq α * (n - α)

/-- Product of the two centered counts less the predicted affine covariance. -/
def acTest (α n a c : ℝ) :=
  pitchTest α n a c * cherryTest α n a c - (fordRho α * n - α * fordSigSq α)

/-- Squared centered pitchfork count less the predicted affine variance. -/
def aaTest (α n a c : ℝ) := pitchTest α n a c ^ 2 - (fordTauSq α * n + pitchOffset α)

variable {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)

include hα

private theorem mu_drift (n : ℝ) :
    (1 - α) * (n - 2 * (fordMu α * n + offset α)) = (n - α) * fordMu α := by
  have hk : 0 < 3 - 2 * α := by linarith [hα.2]
  unfold fordMu offset
  field_simp (disch := first | positivity | linarith)
  ring

private theorem nu_drift (n : ℝ) :
    (2 - α) * (fordMu α * n + offset α) - (3 - 2 * α) * (fordNu α * n + offset α) =
      (n - α) * fordNu α := by
  have hk : 0 < 3 - 2 * α := by linarith [hα.2]
  unfold fordMu fordNu offset
  field_simp (disch := first | positivity | linarith)
  ring

private theorem cc_balance :
    (5 - 4 * α) * fordSigSq α = fordMu α * (1 - fordMu α) := by
  have hk : 0 < 3 - 2 * α := by linarith [hα.2]
  have hl : 0 < 5 - 4 * α := by linarith [hα.2]
  unfold fordMu fordSigSq
  field_simp (disch := first | positivity | linarith)
  ring

private theorem ac_balance (n : ℝ) :
    (n - α) * fordRho α + (5 - 4 * α) * (fordRho α * n - α * fordSigSq α) =
      (2 - α) * fordSigSq α * (n - α) - (1 - α) * (fordNu α * n + offset α) -
        (n - α) * fordMu α * fordNu α := by
  have hk : 0 < 3 - 2 * α := by linarith [hα.2]
  have hl : 0 < 5 - 4 * α := by linarith [hα.2]
  unfold fordMu fordNu fordSigSq fordRho offset
  field_simp (disch := first | positivity | linarith)
  ring

private theorem aa_balance (n : ℝ) :
    (n - α) * fordTauSq α + 2 * (3 - 2 * α) * (fordTauSq α * n + pitchOffset α) =
      2 * (2 - α) * (fordRho α * n - α * fordSigSq α) +
      (2 - α) * (fordMu α * n + offset α) - (fordNu α * n + offset α) -
        (n - α) * fordNu α ^ 2 := by
  have hk : 0 < 3 - 2 * α := by linarith [hα.2]
  have hl : 0 < 5 - 4 * α := by linarith [hα.2]
  have hd : 0 < 7 - 4 * α := by linarith [hα.2]
  unfold fordMu fordNu fordSigSq fordRho fordTauSq offset pitchOffset
  field_simp (disch := first | positivity | linarith)
  ring

/-- The centered cherry test evolves without a forcing term. -/
theorem cherry_step (n a c : ℝ) :
    fourTerms α n a c (cherryTest α (n + 1)) =
      (n - α - 2 * (1 - α)) * cherryTest α n a c := by
  simp only [fourTerms, cherryTest]
  linear_combination mu_drift hα n

/-- The centered pitchfork test is forced by the centered cherry count. -/
theorem pitch_step (n a c : ℝ) :
    fourTerms α n a c (pitchTest α (n + 1)) =
      (n - α - (3 - 2 * α)) * pitchTest α n a c + (2 - α) * cherryTest α n a c := by
  simp only [fourTerms, pitchTest, cherryTest]
  linear_combination nu_drift hα n

/-- The cherry second moment after subtracting the affine part. -/
theorem cc_step (n a c : ℝ) :
    fourTerms α n a c (ccTest α (n + 1)) =
      (n - α - 4 * (1 - α)) * ccTest α n a c -
        2 * (1 - α) * (1 - 2 * fordMu α) * cherryTest α n a c := by
  simp only [fourTerms, ccTest, cherryTest]
  linear_combination (2 * (c - (fordMu α * n + offset α)) + 1 - 2 * fordMu α) *
    mu_drift hα n - (n - α) * cc_balance hα

/-- The product test is driven by the cherry second moment and the two first moments. -/
theorem ac_step (n a c : ℝ) :
    fourTerms α n a c (acTest α (n + 1)) =
      (n - α - (5 - 4 * α)) * acTest α n a c + (2 - α) * ccTest α n a c +
        (2 * (1 - α) * fordNu α - (2 - α) * fordMu α) * cherryTest α n a c +
        ((3 - 2 * α) * fordMu α - (1 - α)) * pitchTest α n a c := by
  simp only [fourTerms, acTest, pitchTest, cherryTest, ccTest]
  linear_combination (a - (fordNu α * n + offset α) - fordNu α) * mu_drift hα n +
    (c - (fordMu α * n + offset α) - fordMu α) * nu_drift hα n - ac_balance hα n

/-- The pitchfork second moment depends on the mixed product and first moments. -/
theorem aa_step (n a c : ℝ) :
    fourTerms α n a c (aaTest α (n + 1)) =
      (n - α - 2 * (3 - 2 * α)) * aaTest α n a c + 2 * (2 - α) * acTest α n a c +
        (2 - α) * (1 - 2 * fordNu α) * cherryTest α n a c +
        (2 * (3 - 2 * α) * fordNu α - 1) * pitchTest α n a c := by
  simp only [fourTerms, aaTest, acTest, cherryTest, pitchTest]
  linear_combination 2 * (a - (fordNu α * n + offset α) - fordNu α) * nu_drift hα n -
    aa_balance hα n

end Domains.Biology.Phylogenetics.FordMoments
