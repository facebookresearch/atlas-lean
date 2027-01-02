/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Sums of increments on a uniform mesh

Label the steps by their left endpoints, assigning time one to the
last step. A uniform bound for the error in successive differences,
after scaling by the step count, gives an error proportional to the
elapsed mesh time between any two steps.
-/

namespace MathlibExt.Geometry.TorusCollapse

/-- For `n > 0` and `0 ≤ t ≤ 1`, the index of the step containing `t`,
with the last index used at the final endpoint. For `n = 0` this returns zero. -/
@[expose] public noncomputable def slot (n : ℕ) (t : ℝ) :=
  min (n - 1) ⌊t * n⌋₊

/-- The ratio `i / n`, the starting time of step `i` when `i < n`. -/
@[expose] public noncomputable def stamp (n i : ℕ) := (i : ℝ) / n

/-- In a nonempty mesh the chosen index is strictly below the step count. -/
public theorem slot_lt {n : ℕ} (hn : 0 < n) (t : ℝ) : slot n t < n :=
  lt_of_le_of_lt (min_le_left _ _) (by omega)

/-- At every time in the closed unit interval the selected starting times
converge to that time as the number of steps tends to infinity. -/
public theorem stamp_tendsto {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n => stamp n (slot n t)) Filter.atTop (nhds t) := by
  have hv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := t)).sub hv
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((Filter.eventually_gt_atTop 0).mono fun n hn => ?_)
    ((Filter.eventually_gt_atTop 0).mono fun n hn => ?_)
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [stamp, le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne', slot, Nat.cast_min,
      Nat.cast_sub hn, Nat.cast_one, le_min_iff]
    exact ⟨by nlinarith [ht.2], by linarith [Nat.lt_floor_add_one (t * n)]⟩
  · rw [stamp, div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le
      (mul_nonneg ht.1 (Nat.cast_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n i j : ℕ} {Z : ℕ → E} {a : E} {c : ℝ}

private theorem mesh_forward (hn : 0 < n) (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ‖(n : ℝ) • (Z (k + 1) - Z k) - a‖ ≤ c) :
    ‖Z j - Z i - (stamp n j - stamp n i) • a‖ ≤ c * |stamp n j - stamp n i| := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : stamp n i ≤ stamp n j := div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn'.le
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  clear hp
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have he : ‖Z (j + 1) - Z j - (n : ℝ)⁻¹ • a‖ ≤ c * (n : ℝ)⁻¹ := by
      have hu := h j hij (by omega)
      rw [← div_eq_mul_inv, le_div_iff₀' hn', ← Real.norm_of_nonneg hn'.le,
        ← norm_smul, smul_sub, Real.norm_of_nonneg hn'.le, smul_inv_smul₀ hn'.ne']
      exact hu
    have hs : stamp n (j + 1) = stamp n j + (n : ℝ)⁻¹ := by
      simp [stamp, add_div, one_div]
    rw [hs, show Z (j + 1) - Z i - (stamp n j + (n : ℝ)⁻¹ - stamp n i) • a =
      (Z (j + 1) - Z j - (n : ℝ)⁻¹ • a) + (Z j - Z i - (stamp n j - stamp n i) • a) by module]
    exact (norm_add_le _ _).trans (by linarith [ih (fun k hk h' => h k hk (by omega))])

/-- A scaled error bound on each edge between two indices of a nonempty
mesh gives an error bound in either direction proportional to elapsed time. -/
public theorem mesh_error (hn : 0 < n)
    (h : ∀ k, min i j ≤ k → k < max i j → ‖(n : ℝ) • (Z (k + 1) - Z k) - a‖ ≤ c) :
    ‖Z j - Z i - (stamp n j - stamp n i) • a‖ ≤ c * |stamp n j - stamp n i| := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij] at h
    exact mesh_forward hn hij h
  rw [min_eq_right hji, max_eq_left hji] at h
  rw [← neg_sub (Z i), ← neg_sub (stamp n i), neg_smul, neg_sub_neg, norm_sub_rev, abs_neg]
  exact mesh_forward hn hji h

end MathlibExt.Geometry.TorusCollapse
