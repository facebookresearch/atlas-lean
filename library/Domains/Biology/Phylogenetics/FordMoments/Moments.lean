/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordMoments.Recurrences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of the Ford counts

The square and product tests were centered at affine functions. Subtracting the product of
the two residual means converts the bounds to ones for the variances and covariance.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for
  the Ford model", Theoretical Population Biology 149 (2023), 27–38,
  <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
  Corollary 4.4, Theorems 4.5–4.6 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.FordMoments

open Filter Asymptotics FordAlphaModel

/-- Mean number of cherries. -/
def cherryMean (α : ℝ) (n : ℕ) := mean α n (fun _ c ↦ c)

/-- Mean number of pitchforks. -/
def pitchMean (α : ℝ) (n : ℕ) := mean α n (fun a _ ↦ a)

/-- Variance of the cherry count, from its first two moments. -/
def cherryVar (α : ℝ) (n : ℕ) := mean α n (fun _ c ↦ c ^ 2) - cherryMean α n ^ 2

/-- Variance of the pitchfork count, from its first two moments. -/
def pitchVar (α : ℝ) (n : ℕ) := mean α n (fun a _ ↦ a ^ 2) - pitchMean α n ^ 2

/-- Covariance of the two counts. -/
def countCov (α : ℝ) (n : ℕ) := mean α n (fun a c ↦ a * c) - pitchMean α n * cherryMean α n

/-- Pearson correlation of the counts. Division is totalized at zero variance; both
variances are positive eventually for `0 ≤ α < 1`. -/
def countCorr (α : ℝ) (n : ℕ) :=
  countCov α n / (Real.sqrt (pitchVar α n) * Real.sqrt (cherryVar α n))

variable {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}

include hα

private theorem subtract_const (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ) (b : ℝ) :
    mean α n (fun a c ↦ f a c - b) = mean α n f - b := by
  have e : (fun a c ↦ f a c - b) = f - b • (fun _ _ : ℝ ↦ (1 : ℝ)) := by
    funext a c
    simp
  rw [e, map_sub, map_smul, mean_one hα hn, smul_eq_mul, mul_one]

private theorem correct_product (hn : 2 ≤ n) (f g : ℝ → ℝ → ℝ) (u v b : ℝ) :
    mean α n (fun a c ↦ (f a c - u) * (g a c - v) - b) -
      mean α n (fun a c ↦ f a c - u) * mean α n (fun a c ↦ g a c - v) =
    mean α n (fun a c ↦ f a c * g a c) - mean α n f * mean α n g - b := by
  have e : (fun a c ↦ (f a c - u) * (g a c - v)) =
      (fun a c ↦ f a c * g a c) - v • f - u • g + (u * v) • (fun _ _ : ℝ ↦ (1 : ℝ)) := by
    funext a c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [subtract_const hα hn (fun a c ↦ (f a c - u) * (g a c - v)),
    subtract_const hα hn f, subtract_const hα hn g, e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, mean_one hα hn]
  ring

private theorem correct_square (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ) (u b : ℝ) :
    mean α n (fun a c ↦ (f a c - u) ^ 2 - b) -
      mean α n (fun a c ↦ f a c - u) * mean α n (fun a c ↦ f a c - u) =
    mean α n (fun a c ↦ f a c ^ 2) - mean α n f ^ 2 - b := by
  simpa only [sq] using correct_product hα hn f f u u b

private theorem product_bound {f g : ℕ → ℝ} (hf : f =O[atTop] decay α) (hg : g =O[atTop] decay α) :
    (fun n ↦ f n * g n) =O[atTop] decay α := by
  refine (hf.mul hg).trans (IsBigO.of_bound' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : decay α n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [hα.2])
  have hp : 0 ≤ decay α n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp he

/-- Exact cherry mean starting with the three-leaf tree. -/
theorem cherry_mean_eq (hn : 3 ≤ n) :
    cherryMean α n = fordMu α * n + offset α + cherryCorrection α n := by
  have h := cherry_exact hα hn
  have e := subtract_const hα (n := n) (by omega) (fun _ c ↦ c) (fordMu α * n + offset α)
  change residual α cherryTest n = cherryMean α n - _ at e
  rw [h] at e
  linarith

/-- The two first moments, both variances and the covariance have errors bounded by a
constant times `n^(-2(1-α))` after subtracting their respective affine terms. -/
theorem moment_bounds :
    (cherryCorrection α =O[atTop] decay α) ∧
    ((fun n ↦ pitchMean α n - (fordNu α * n + offset α)) =O[atTop] decay α) ∧
    ((fun n ↦ cherryVar α n - fordSigSq α * (n - α)) =O[atTop] decay α) ∧
    ((fun n ↦ countCov α n - (fordRho α * n - α * fordSigSq α)) =O[atTop] decay α) ∧
    ((fun n ↦ pitchVar α n - (fordTauSq α * n + pitchOffset α)) =O[atTop] decay α) := by
  obtain ⟨hc, ha, hcc, hac, haa⟩ := centered_bounds hα
  refine ⟨hc.congr' ?_ .rfl, ha.congr' ?_ .rfl,
    (hcc.sub (product_bound hα hc hc)).congr' ?_ .rfl,
    (hac.sub (product_bound hα ha hc)).congr' ?_ .rfl,
    (haa.sub (product_bound hα ha ha)).congr' ?_ .rfl⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn using cherry_exact hα hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact subtract_const hα hn (fun a _ ↦ a) _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact correct_square hα hn (fun _ c ↦ c) (fordMu α * n + offset α) _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact correct_product hα hn (fun a _ ↦ a) (fun _ c ↦ c) (fordNu α * n + offset α)
      (fordMu α * n + offset α) _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact correct_square hα hn (fun a _ ↦ a) (fordNu α * n + offset α) _

end Domains.Biology.Phylogenetics.FordMoments
