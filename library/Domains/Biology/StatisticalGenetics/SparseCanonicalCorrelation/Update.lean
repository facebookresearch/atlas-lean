/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Analysis.Convex.SoftThresholdBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soft threshold certificates for sparse canonical correlation updates -/

@[expose] public section

namespace WantedExt.Biology.SparseCanonicalCorrelationWanted

open Matrix Finset
open Cslib.MachineLearning.LeastSquares

/-- Squared Euclidean length, independent of the sup norm on function spaces. -/
noncomputable def squareLength {p : ℕ} (w : Fin p → ℝ) : ℝ :=
  ∑ i, w i ^ 2

/-- A weight vector `w` is feasible for the bound `c` when its squared Euclidean length is at most
`1` and its `ℓ₁` norm `∑ i, |w i|` is at most `c` (the diagonal CCA constraint). -/
def Feasible {p : ℕ} (c : ℝ) (w : Fin p → ℝ) : Prop :=
  squareLength w ≤ 1 ∧ ∑ i, |w i| ≤ c

/-- The CCA cross-product objective `uᵀ C v`, that is `u ⬝ᵥ (C *ᵥ v)`, for a cross-product matrix
`C` and weight vectors `u` and `v`. -/
noncomputable def objective {p₁ p₂ : ℕ} (C : Matrix (Fin p₁) (Fin p₂) ℝ)
    (u : Fin p₁ → ℝ) (v : Fin p₂ → ℝ) : ℝ :=
  u ⬝ᵥ (C *ᵥ v)

/-- For `t ≥ 0`, the soft threshold `softThreshold t z` minimizes `(z - s) ^ 2 + 2 * t * |s|` over
all real `s`, and it is `0` when `|z| ≤ t`. -/
theorem softThreshold_certificate (t z : ℝ) (ht : 0 ≤ t) :
    (∀ s : ℝ, (z - softThreshold t z) ^ 2 + 2 * t * |softThreshold t z| ≤
      (z - s) ^ 2 + 2 * t * |s|) ∧ (|z| ≤ t → softThreshold t z = 0) := by
  refine ⟨fun s => softThreshold_le ht z s, ?_⟩
  intro hz
  have h := abs_le.mp hz
  simp only [softThreshold, not_lt.mpr h.2, not_lt.mpr h.1, ite_false]

/-- An exact coordinate maximum with a soft threshold KKT certificate. Strictly subthreshold
coordinates vanish, including when the Euclidean multiplier is zero and ties remain. -/
def IsSparseUpdate {p : ℕ} (z : Fin p → ℝ) (c : ℝ) (w : Fin p → ℝ) : Prop :=
  Feasible c w ∧ (∀ w', Feasible c w' → w' ⬝ᵥ z ≤ w ⬝ᵥ z) ∧
    ∃ t μ : ℝ, 0 ≤ t ∧ 0 ≤ μ ∧
      (∀ i, softThreshold t (z i) = μ * w i) ∧
      t * ((∑ i, |w i|) - c) = 0 ∧ μ * (squareLength w - 1) = 0 ∧
      ∀ i, |z i| < t → w i = 0

open NormedSpace SoftThresholdBlock WithLp
open scoped InnerProductSpace

variable {p : ℕ} {c t : ℝ} {a u : EuclideanSpace ℝ (Fin p)}

private lemma softThreshold_eq_residual (ht : 0 ≤ t) (i : Fin p) :
    softThreshold t (a i) = residual a t i := by
  change softThreshold t (a i) = Real.sign (a i) * max (|a i| - t) 0
  unfold softThreshold
  split_ifs with h h'
  · have hp := ht.trans_lt h
    rw [Real.sign_of_pos hp, abs_of_pos hp, max_eq_left (sub_nonneg.mpr h.le), one_mul]
  · have hn : a i < 0 := by linarith
    rw [Real.sign_of_neg hn, abs_of_neg hn, max_eq_left (by linarith : 0 ≤ -a i - t)]
    ring
  · have hle : |a i| ≤ t := abs_le.mpr ⟨le_of_not_gt h', le_of_not_gt h⟩
    rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]

-- When the residual is nonzero, every maximizer must coincide with its normalization.
-- This lets us certify both coordinates of the same pair, without reselecting either one.
private lemma eq_normalize_of_isMaxOn (ht : 0 ≤ t) (hr : residual a t ≠ 0)
    (hu : u ∈ feasible c) (hm : IsMaxOn (inner ℝ a) (feasible c) u)
    (hv : normalize (residual a t) ∈ feasible c)
    (hs : t = 0 ∨ mass (normalize (residual a t)) = c) :
    u = normalize (residual a t) := by
  let r := residual a t
  let v := normalize r
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hvnorm : ‖v‖ = 1 := norm_normalize hr
  have hres (i : Fin p) : r i = softThreshold t (a i) := (softThreshold_eq_residual ht i).symm
  have hclip : ⟪a - r, v⟫_ℝ = t * c := by
    calc
      _ = t * mass v := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mass, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        change ‖r‖⁻¹ * r i * (a i - r i) = t * |‖r‖⁻¹ * r i|
        rw [abs_mul, abs_of_pos (inv_pos.mpr hrpos),
          hres i, softThreshold]
        split_ifs with h h'
        · rw [abs_of_pos (sub_pos.mpr h)]; ring
        · rw [abs_of_neg (by linarith : a i + t < 0)]; ring
        · simp
      _ = t * c := by rcases hs with h | h <;> simp [v, r, h]
  have hbound : ⟪a - r, u⟫_ℝ ≤ t * c := by
    have hz : residual (a - r) t = 0 := by
      ext i
      rw [← softThreshold_eq_residual ht]
      apply (softThreshold_certificate t _ ht).2
      change |a i - r i| ≤ t
      rw [hres i, softThreshold]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    simpa [hz] using dual_bound (a - r) ht hu
  have hrv : ⟪r, v⟫_ℝ = ‖r‖ := by
    rw [show v = ‖r‖⁻¹ • r from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left] at hclip hbound
  have hscore : ⟪a, v⟫_ℝ ≤ ⟪a, u⟫_ℝ := hm hv
  have hvu : 1 ≤ ⟪v, u⟫_ℝ := by
    rw [show v = ‖r‖⁻¹ • r from rfl, real_inner_smul_left, le_inv_mul_iff₀ hrpos, mul_one]
    linarith
  suffices ‖v - u‖ = 0 from (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  nlinarith [norm_sub_sq_real v u, hu.1, norm_nonneg u, norm_nonneg (v - u)]

/-- Every feasible maximizer of a block score at a nonnegative budget has a sparse update
certificate, including maximizers supported on several tied peak coordinates. -/
theorem IsSparseUpdate.of_isMaxOn (hc : 0 ≤ c) (hu : u ∈ feasible c)
    (hm : IsMaxOn (inner ℝ a) (feasible c) u) : IsSparseUpdate a.ofLp c u.ofLp := by
  have sq (w : EuclideanSpace ℝ (Fin p)) : squareLength w.ofLp = ‖w‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq w).symm
  refine ⟨⟨?_, hu.2⟩, ?_, ?_⟩
  · rw [sq, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]
    exact hu.1
  · intro w hw
    have hw' : toLp 2 w ∈ feasible c := by
      refine ⟨?_, hw.2⟩
      have he : squareLength (toLp 2 w).ofLp ≤ 1 := hw.1
      rwa [sq, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)] at he
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hm hw'
  by_cases ha : a = 0
  · subst a
    exact ⟨0, 0, le_rfl, le_rfl, by simp [softThreshold], by simp, by simp, by simp⟩
  by_cases ht : c ≤ Real.sqrt (top a).card
  · obtain ⟨he, hs⟩ := (tied_optimal_iff ha hc ht hu).mp hm
    refine ⟨‖a.ofLp‖, 0, norm_nonneg _, le_rfl, ?_, ?_, by simp, ?_⟩
    · intro i
      rw [zero_mul]
      exact (softThreshold_certificate _ _ (norm_nonneg _)).2 (norm_le_pi_norm a.ofLp i)
    · change ‖a.ofLp‖ * (mass u - c) = 0
      rw [he, sub_self, mul_zero]
    · intro i hi
      by_contra hn
      exact hi.ne (mem_filter.mp (hs i hn).1).2
  obtain ⟨t, ht', hr, hz, hpos, hv, _⟩ := exists_normalized_optimal ha (le_of_not_ge ht)
  have hs : t = 0 ∨ mass (normalize (residual a t)) = c :=
    (le_or_gt (mass a / ‖a‖) c).imp hz (fun h => (hpos h).2)
  obtain rfl := eq_normalize_of_isMaxOn ht'.1 hr hu hm hv hs
  refine ⟨t, ‖residual a t‖, ht'.1, norm_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [softThreshold_eq_residual ht'.1]
    change residual a t i = ‖residual a t‖ * (‖residual a t‖⁻¹ * residual a t i)
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_mul]
  · change t * (mass (normalize (residual a t)) - c) = 0
    rcases hs with h | h <;> rw [h] <;> ring
  · rw [sq, norm_normalize hr]; ring
  · intro i hi
    change ‖residual a t‖⁻¹ * residual a t i = 0
    rw [← softThreshold_eq_residual ht'.1, (softThreshold_certificate _ _ ht'.1).2 hi.le, mul_zero]

end WantedExt.Biology.SparseCanonicalCorrelationWanted
