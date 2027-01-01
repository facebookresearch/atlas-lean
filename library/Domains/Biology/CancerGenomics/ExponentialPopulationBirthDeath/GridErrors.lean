/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.SecondMoments
import Mathlib.Tactic

/-!
# Two processes with summable grid errors

Subtract the leading multiple of the population from a characteristic sum.
For population increments, the root remainder also sees births in the
short interval between the two observations. The compact envelope at the
length of the interval suffices to bound these births.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t d : ℝ} {u : PMF ℕ} {χ X Y : ℝ → Noise → ℝ}

private lemma local_diff (hX : LocalSquare u X) (hY : LocalSquare u Y) (b : ℝ) :
    LocalSquare u (fun t ω ↦ X t ω - b * Y t ω) := by
  refine ⟨hX.measurable.sub (measurable_const.mul hY.measurable), fun R ↦ ?_⟩
  obtain ⟨_, hx, h₁⟩ := hX.bound R
  obtain ⟨_, hy, h₂⟩ := hY.bound R
  refine ⟨_, hx.add (hy.const_mul ‖b‖), ?_⟩
  filter_upwards [h₁, h₂] with ω hw hw' s hs hsr
  refine (norm_sub_le ..).trans (add_le_add (hw _ hs hsr) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hw' _ hs hsr) (norm_nonneg _)

private lemma avg_diff (hX : LocalSquare u X) (hY : LocalSquare u Y) (b : ℝ) (ht : 0 ≤ t) :
    avg u (fun t ω ↦ X t ω - b * Y t ω) t = avg u X t - b * avg u Y t := by
  unfold avg
  rw [integral_sub ((hX.memLp ht).integrable one_le_two)
    (((hY.memLp ht).integrable one_le_two).const_mul _), integral_const_mul]

private lemma children_diff (X Y : ℝ → Noise → ℝ) (b t : ℝ) (ω : Noise) :
    children a (fun t ω ↦ X t ω - b * Y t ω) t ω =
      children a X t ω - b * children a Y t ω := by
  unfold children
  split <;> ring

/-- For positive rates and supercritical binary offspring, subtracting the
leading multiple of the population gives a controlled process for any
admissible contribution. -/
public theorem IsToll.controlled (h : IsToll a ν χ) (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hr : 0 < growthRate a u) :
    Controlled a u (fun t ω ↦ total a χ t ω - coefficient a u χ * total a (living a) t ω) := by
  have hX := h.localSquare ha hν hu
  have hY := (isToll_living a ν).localSquare ha hν hu
  let c := coefficient a u χ
  refine ⟨local_diff hX hY c, ?_, ?_⟩
  · obtain ⟨B, hb⟩ := h.mean_error ha hν hu hr
    refine ⟨B, fun t ht ↦ ?_⟩
    rw [avg_diff hX hY _ ht, avg_total_living ha hu ht]
    exact hb t ht
  · have hW := (capacity_bound ha hν u).2
    refine ⟨_, hW.add (hW.const_mul |c|), ?_⟩
    filter_upwards [ae_good ha hν hu] with ω hw t ht
    rw [children_diff, total_eq_add_children ha hw χ ht,
      total_eq_add_children ha hw (living a) ht]
    have he (x y z w : ℝ) : x + y - c * (z + w) - (y - c * w) = x - c * z := by ring
    rw [he]
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (h.nonneg ..)]
      exact h.bound _ _ hw.root
    · rw [abs_mul, abs_of_nonneg ((isToll_living a ν).nonneg ..)]
      exact mul_le_mul_of_nonneg_left ((isToll_living a ν).bound _ _ hw.root) (abs_nonneg _)

private lemma local_shift (hX : LocalSquare u X) (hd : 0 ≤ d) :
    LocalSquare u (fun t ω ↦ X (t + d) ω) := by
  refine ⟨hX.measurable.comp ((measurable_fst.add measurable_const).prodMk measurable_snd),
    fun R ↦ ?_⟩
  obtain ⟨_, hW, hb⟩ := hX.bound (R + d)
  exact ⟨_, hW, hb.mono fun _ hw s hs hsr ↦ hw _ (add_nonneg hs hd) (by gcongr)⟩

private lemma shift_residual (ha : 0 < a) (hd : 0 ≤ d) {ω : Noise} (hw : Good a ν ω)
    (ht : 0 ≤ t) :
    |total a (living a) (t + d) ω -
      children a (fun s ω ↦ total a (living a) (s + d) ω) t ω| ≤
        1 + (envelope a ν d (subtree [0] ω) + envelope a ν d (subtree [1] ω)) := by
  have hZ := isToll_living a ν
  have h₀ := envelope_nonneg a ν d (subtree [0] ω)
  have h₁ := envelope_nonneg a ν d (subtree [1] ω)
  rw [total_eq_add_children ha hw (living a) (add_nonneg ht hd)]
  by_cases hl : lifetime a ω [] ≤ t
  · have hl' : lifetime a ω [] ≤ t + d := hl.trans (le_add_of_nonneg_right hd)
    have he : t + d - lifetime a ω [] = t - lifetime a ω [] + d := by ring
    simp only [children, hl, hl', true_and, he, add_sub_cancel_right]
    rw [abs_of_nonneg (hZ.nonneg ..)]
    unfold living
    split <;> linarith
  · simp only [children, hl, false_and, ↓reduceIte, sub_zero]
    have hle : t + d - lifetime a ω [] ≤ d := by linarith
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (hZ.nonneg ..)]
      unfold living
      split <;> simp
    · split
      · rw [abs_of_nonneg (add_nonneg (hZ.total_nonneg ..) (hZ.total_nonneg ..))]
        exact add_le_add (hZ.total_le (hw.shift _) hle) (hZ.total_le (hw.shift _) hle)
      · rw [abs_zero]
        exact add_nonneg h₀ h₁

/-- The difference of the population at times separated by `d ≥ 0`, corrected
for expected growth, is controlled for positive lifetime rate and binary
offspring. -/
public theorem controlled_increment (ha : 0 < a) (hu : u 0 + u 2 = 1) (hd : 0 ≤ d) :
    Controlled a u (fun t ω ↦ total a (living a) (t + d) ω -
      exp (growthRate a u * d) * total a (living a) t ω) := by
  have hZ := (isToll_living a 1).localSquare ha one_pos hu
  let b := exp (growthRate a u * d)
  refine ⟨local_diff (local_shift hZ hd) hZ b, ⟨0, fun t ht ↦ ?_⟩, ?_⟩
  · rw [avg_diff (local_shift hZ hd) hZ _ ht]
    change |avg u (total a (living a)) (t + d) - _| ≤ 0
    rw [avg_total_living ha hu (add_nonneg ht hd), avg_total_living ha hu ht, mul_add,
      exp_add, mul_comm, sub_self, abs_zero]
  · have hw (k : ℕ) := (memLp_envelope ha one_pos u d).comp_measurePreserving
      (measurePreserving_subtree u [k])
    refine ⟨_, ((memLp_const (1 : ℝ)).add ((hw 0).add (hw 1))).add (memLp_const |b|), ?_⟩
    filter_upwards [ae_good ha one_pos hu] with ω h t ht
    have he (x y z w : ℝ) : x - b * (y + z) - (w - b * z) = x - w - b * y := by ring
    rw [children_diff, total_eq_add_children ha h (living a) ht, he]
    refine (abs_sub ..).trans (add_le_add (shift_residual ha hd h ht) ?_)
    change |b * living a t ω| ≤ |b|
    unfold living
    split <;> simp

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
