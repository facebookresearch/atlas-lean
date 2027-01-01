/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exponentially widening tubes and finite increments
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis

noncomputable section

open Filter Topology Rates Finset

/-- Radius of a tube on the unit interval. -/
def width (L d u : ℝ) := d * Real.exp (L*u)

variable {s : Slab} {K : ℕ} {L d t u v : ℝ}

-- For `L ≥ 0` and `d > 0`, the width on `[0,1]` lies between `d` and `d*exp L`.
theorem width_bounds (hL : 0 ≤ L) (hd : 0 < d) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    d ≤ width L d u ∧ width L d u ≤ d * Real.exp L := by
  unfold width
  exact ⟨le_mul_of_one_le_right hd.le (Real.one_le_exp_iff.mpr (mul_nonneg hL hu.1)),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right hL hu.2)) hd.le⟩

-- For `d > 0`, the tangent at `u` bounds the exponential width at `v` from below.
private theorem width_growth (hd : 0 < d) (L u v : ℝ) :
    L * width L d u * (v-u) ≤ width L d v - width L d u := by
  have h := Real.add_one_le_exp (L*(v-u))
  have he : width L d v = width L d u * Real.exp (L*(v-u)) := by
    rw [width,width,mul_assoc,← Real.exp_add,show L*u + L*(v-u) = L*v by ring]
  have hp : 0 ≤ width L d u := by unfold width; positivity
  rw [he]; linarith only [mul_le_mul_of_nonneg_left h hp]

private theorem local_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (ht : 0 < t) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |v-u| ≤ δ → |f v - f u| ≤ t := by
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) t ht
  filter_upwards [(gt_mem_nhds hη).filter_mono nhdsWithin_le_nhds] with δ hδ
  intro u hu v hv hd
  simpa only [Real.dist_eq] using (h v hv u hu (by rw [Real.dist_eq]; exact hd.trans_lt hδ)).le

-- On a good slab, positive width parameter and tolerance permit one mesh size for all axes in
-- the finite family on `[0,1]`.
theorem mesh (hs : Good s) (K : ℕ) (L : ℝ) (hd : 0 < d) (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, u < v → v-u ≤ δ →
      ∀ i ∈ axes K,
        |(target s i v + width L d v) - (target s i u + width L d u)| ≤ t ∧
        (speed s i u - t + L*width L d u)*(v-u) ≤
          (target s i v + width L d v) - (target s i u + width L d u) := by
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j : ↥(axes K),
      (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, |v-u| ≤ δ →
        |(target s j.val v + width L d v) - (target s j.val u + width L d u)| ≤ t) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, |v-u| ≤ δ →
        |speed s j.val v - speed s j.val u| ≤ t) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousOn (fun v => target s i.val v + width L d v) (Set.Icc (0:ℝ) 1) :=
      (target_cont hs i.val).add (by unfold width; fun_prop)
    exact (local_cont hc ht).and (local_cont (speed_cont hs i.val) ht)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h⟩ := (hp.and hm).exists
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv huv hstep i hi
  obtain ⟨h₁,h₂⟩ := h ⟨i,hi⟩
  refine ⟨h₁ u hu v hv (by rw [abs_of_pos (sub_pos.mpr huv)]; exact hstep),?_⟩
  have hsub : Set.Icc u v ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hu.1 hv.2
  have hdiff : DifferentiableOn ℝ (target s i) (Set.Ioo u v) := by
    intro c hc
    obtain ⟨_,he,_⟩ := deriv hs (hsub (Set.Ioo_subset_Icc_self hc)) i
    exact he.differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hder⟩ := exists_deriv_eq_slope _ huv ((target_cont hs i).mono hsub) hdiff
  have hc' := hsub (Set.Ioo_subset_Icc_self hc)
  have hcmp := h₂ u hu c hc' (by rw [abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2])
  obtain ⟨z,hz,hb⟩ := deriv hs hc' i
  rw [hz.deriv] at hder
  have he : speed s i u - t ≤ z := by
    change |speed s i c - speed s i u| ≤ t at hcmp
    linarith only [hb,abs_le.mp hcmp]
  rw [hder,le_div_iff₀ (sub_pos.mpr huv)] at he
  linarith only [he,width_growth hd L u v]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis
