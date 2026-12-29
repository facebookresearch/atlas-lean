/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.LogPhase
public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform alternating tail bound

The variation of the cutoff is bounded independently of its scale. Summation by parts
combines that bound and the monotonicity of the real powers with the logarithmic phase
estimate. The constant does not depend on the positive real part of the exponent.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset
open scoped Real ContDiff

private lemma variation : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ m N : ℕ,
    ∑ j ∈ range N, |cutoff ((m + (j : ℝ) + 1) / (32 * T)) -
      cutoff ((m + (j : ℝ)) / (32 * T))| ≤ C := by
  have hd : ContDiff ℝ ∞ ⇑cutoff := cutoff.contDiff
  obtain ⟨K, h⟩ := cutoff.hasCompactSupport.deriv.exists_bound_of_continuous
    (hd.continuous_deriv (by simp))
  have hk := (norm_nonneg _).trans (h 0)
  refine ⟨3 * K, by positivity, ?_⟩
  intro T hT m N
  have ht := zero_lt_one.trans_le hT
  let f (j : ℕ) := |cutoff ((m + (j : ℝ) + 1) / (32 * T)) -
    cutoff ((m + (j : ℝ)) / (32 * T))|
  let S := (range N).filter fun j : ℕ ↦ (j : ℝ) < 64 * T
  have he : ∑ j ∈ S, f j = ∑ j ∈ range N, f j := by
    refine sum_subset (filter_subset _ _) ?_
    intro j hj hj'
    have h₁ : 64 * T ≤ j := le_of_not_gt fun h ↦ hj' (mem_filter.mpr ⟨hj, h⟩)
    have hz (x : ℝ) (hx : 64 * T ≤ x) : cutoff (x / (32 * T)) = 0 := by
      apply cutoff_zero
      exact le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith)) (le_abs_self _)
    simp [f, hz ((m : ℝ) + j + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m]),
      hz (m + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  have hcard : (S.card : ℝ) ≤ 64 * T + 1 := by
    have hs : S ⊆ range (⌊64 * T⌋₊ + 1) := fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (mem_filter.mp hi).2.le))
    have hl := card_le_card hs
    rw [card_range] at hl
    have hh : (S.card : ℝ) ≤ (⌊64 * T⌋₊ : ℝ) + 1 := by exact_mod_cast hl
    linarith [Nat.floor_le (show 0 ≤ 64 * T by positivity)]
  change ∑ j ∈ range N, f j ≤ _
  rw [← he]
  refine (sum_le_card_nsmul _ _ (K * (1 / (32 * T))) ?_).trans ?_
  · intro j _
    let x := ((m : ℝ) + j) / (32 * T)
    let y := ((m : ℝ) + j + 1) / (32 * T)
    have hxy : y - x = 1 / (32 * T) := by unfold x y; ring
    have hb := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hd.differentiable (by simp) x) (fun x _ ↦ h x)
      (Set.mem_univ x) (Set.mem_univ y)
    rw [hxy, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (32 * T)), Real.norm_eq_abs] at hb
    exact hb
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K * (1 / (32 * T)))).trans
      (by field_simp; nlinarith)

private lemma partial_summation {K C R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (c r : ℕ → ℝ) (f : ℕ → ℂ) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ j, r j ∈ Set.Icc 0 R) (hd : Antitone r)
    (hv : ∀ n, ∑ j ∈ range n, |c (j + 1) - c j| ≤ C)
    (hf : ∀ n, ‖∑ j ∈ range n, f j‖ ≤ K) (N : ℕ) :
    ‖∑ j ∈ range N, ((1 - c j) * r j) • f j‖ ≤ (2 + C) * K * R := by
  let w := fun j ↦ (1 - c j) * r j
  have hw (j : ℕ) : ‖w j‖ ≤ R := by
    have h := sub_nonneg.mpr (hc j).2
    rw [Real.norm_of_nonneg (show 0 ≤ w j from mul_nonneg h (hr j).1)]
    exact (mul_le_of_le_one_left (hr j).1 (sub_le_self _ (hc j).1)).trans (hr j).2
  have hdiff (j : ℕ) : ‖w (j + 1) - w j‖ ≤ (r j - r (j + 1)) + R * |c (j + 1) - c j| := by
    have he : w (j + 1) - w j = (1 - c j) * (r (j + 1) - r j) -
        r (j + 1) * (c (j + 1) - c j) := by unfold w; ring
    rw [Real.norm_eq_abs, he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hc j).2),
      abs_of_nonpos (sub_nonpos.mpr (hd (Nat.le_succ j))), neg_sub,
      abs_of_nonneg (hr (j + 1)).1]
    exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr (hd (Nat.le_succ j)))
      (sub_le_self _ (hc j).1)) (mul_le_mul_of_nonneg_right (hr _).2 (abs_nonneg _))
  have hsum (n : ℕ) : ∑ j ∈ range n, ‖w (j + 1) - w j‖ ≤ R + R * C := by
    refine (sum_le_sum fun j _ ↦ hdiff j).trans ?_
    rw [sum_add_distrib, sum_range_sub', ← mul_sum]
    exact add_le_add ((sub_le_self _ (hr n).1).trans (hr 0).2)
      (mul_le_mul_of_nonneg_left (hv n) hR)
  change ‖∑ j ∈ range N, w j • f j‖ ≤ _
  rw [sum_range_by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  refine le_trans (b := R * K + (R + R * C) * K) ?_ (by apply le_of_eq; ring)
  refine add_le_add (mul_le_mul (hw _) (hf _) (norm_nonneg _) hR) ((norm_sum_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hsum (N - 1)) hK)
  rw [sum_mul]
  exact sum_le_sum fun j _ ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

/-- **Tail after smooth truncation.** There exists an absolute `K > 0` such that for every
`σ > 0`, `T ≥ 1`, natural initial index `m ≥ T` and `0 ≤ t ≤ m`, removing the cutoff in the
alternating sum of any length starting at `m` changes its value by at most `K T^(-σ)` in norm. -/
public theorem alternating_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ (σ T t : ℝ) (m N : ℕ), 0 < σ → 1 ≤ T → 0 ≤ t → t ≤ m → T ≤ m →
      ‖∑ j ∈ range N, ((1 - cutoff (((m + j : ℕ) : ℝ) / (32 * T))) *
        ((m + j : ℕ) : ℝ) ^ (-σ)) • oscillation t (m + j)‖ ≤ K * T ^ (-σ) := by
  obtain ⟨C, hC, hc⟩ := variation
  refine ⟨(2 + C) * (1 + |Real.cot (π / 8)|), by positivity, ?_⟩
  intro σ T t m N hσ hT ht htm hm
  have ht0 := zero_lt_one.trans_le hT
  have hm0 : 0 < m := by exact_mod_cast ht0.trans_le hm
  refine partial_summation (C := C) (by positivity) (by positivity)
    (fun j ↦ cutoff (((m + j : ℕ) : ℝ) / (32 * T))) (fun j ↦ ((m + j : ℕ) : ℝ) ^ (-σ))
    (fun j ↦ oscillation t (m + j)) (fun _ ↦ ⟨cutoff.nonneg, cutoff.le_one⟩) ?_ ?_ ?_ ?_ N
  · intro j
    exact ⟨by positivity, Real.rpow_le_rpow_of_nonpos ht0
      (hm.trans (by exact_mod_cast Nat.le_add_right m j)) (neg_nonpos.mpr hσ.le)⟩
  · intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left hij m)
      (neg_nonpos.mpr hσ.le)
  · intro n
    simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hc T hT m n
  · intro n
    exact (oscillation_sum hm0 ht htm n).trans (le_add_of_nonneg_left zero_le_one)

end MetaMathlibExt.ZetaTwelfthMoment
