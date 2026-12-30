/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.DiscreteWeights
public import Mathlib.Data.Finset.SymmDiff

/-! # Correlation under a single toggle

Toggling membership of an integer pairs the finite subsets. The ratio between the two
weights in each pair is given by one site factor. Reindexing the convergent sum yields
the normalized correlation exactly.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open scoped symmDiff Topology
open Filter

private def flip (j : ℤ) : Equiv.Perm (Finset ℤ) where
  toFun E := E ∆ {j}
  invFun E := E ∆ {j}
  left_inv := symmDiff_symmDiff_cancel_right _
  right_inv := symmDiff_symmDiff_cancel_right _

private theorem flip_weights (n : ℕ) (j : ℤ) (E : Finset ℤ) :
    let r := (1 - siteCoefficient n j) / (1 + siteCoefficient n j)
    subsetWeight n (flip j E) = r * subsetWeight n E ∨
      subsetWeight n E = r * subsetWeight n (flip j E) := by
  classical
  dsimp only
  by_cases h : j ∈ E
  · right
    have he : flip j E = E.erase j := by
      ext i
      by_cases hi : i = j <;> simp_all [flip, Finset.mem_symmDiff]
    rw [he]
    exact (E.mul_prod_erase _ h).symm
  · left
    have he : flip j E = insert j E := by
      ext i
      by_cases hi : i = j <;> simp [flip, Finset.mem_symmDiff, hi, h]
    simp [he, subsetWeight, Finset.prod_insert h]

/-- For positive `n`, the correlation of the finite-subset weights with their translate by
toggling an integer `j`, divided by their squared norm, is `(1 - a²)/(1 + a²)`, where `a`
is the coefficient at `j`. -/
theorem toggleCorrelation {n : ℕ} (hn : 0 < n) (j : ℤ) :
    (∑' E : Finset ℤ, subsetWeight n E * subsetWeight n (E ∆ {j})) /
      (∑' E : Finset ℤ, subsetWeight n E ^ 2) =
      (1 - siteCoefficient n j ^ 2) / (1 + siteCoefficient n j ^ 2) := by
  let w := subsetWeight n
  let r := (1 - siteCoefficient n j) / (1 + siteCoefficient n j)
  have hs := subsetWeight_square_summable hn
  have ht : Summable (fun E => w (flip j E) ^ 2) := (flip j).summable_iff.mpr hs
  have hnorm : 0 < ∑' E, w E ^ 2 := hs.tsum_pos (fun _ => sq_nonneg _) ∅ (by simp [subsetWeight])
  have hp (E : Finset ℤ) : (1 + r ^ 2) * (w E * w (flip j E)) =
      r * (w E ^ 2 + w (flip j E) ^ 2) := by
    rcases flip_weights n j E with h | h
    · change w (flip j E) = r * w E at h
      rw [h]; ring
    · change w E = r * w (flip j E) at h
      rw [h]; ring
  have hsum : (∑' E, (1 + r ^ 2) * (w E * w (flip j E))) =
      ∑' E, r * (w E ^ 2 + w (flip j E) ^ 2) := tsum_congr hp
  rw [tsum_mul_left, tsum_mul_left, hs.tsum_add ht, (flip j).tsum_eq (fun E => w E ^ 2)] at hsum
  have hrpos : 0 < 1 + r ^ 2 := by positivity
  change (∑' E, w E * w (flip j E)) / _ = _
  calc
    _ = 2 * r / (1 + r ^ 2) := by
      apply (div_eq_div_iff hnorm.ne' hrpos.ne').mpr
      linear_combination hsum
    _ = _ := by
      have ha : 0 < siteCoefficient n j := Real.exp_pos _
      dsimp [r]
      field_simp
      ring

/-- Toggling zero is asymptotically invariant in normalized correlation as `n → ∞`. -/
theorem toggleCorrelation_zero_tendsto : Tendsto (fun n : ℕ =>
    (∑' E : Finset ℤ, subsetWeight n E * subsetWeight n (E ∆ {0})) /
    (∑' E : Finset ℤ, subsetWeight n E ^ 2)) atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).add (he.pow 2)
  have ht := h.div h' (by norm_num)
  apply Filter.Tendsto.congr' _ (by simpa using ht)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [toggleCorrelation (by omega : 0 < n) 0]
  simp [siteCoefficient]

end MathlibExt.GroupTheory.JuschenkoMonod
