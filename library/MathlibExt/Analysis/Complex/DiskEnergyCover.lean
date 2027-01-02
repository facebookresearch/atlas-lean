/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing disks where a holomorphic function is large

Bound evaluation by the square integral on each disk. A maximal family of disjoint disks
then bounds the size of a cover in terms of the total integral.
-/

public section
open Set Metric MeasureTheory Real

namespace Complex

variable {F : ℂ → ℂ} {a : ℂ} {r R L : ℝ}

private lemma disk_integral (hf : DifferentiableOn ℂ F (ball 0 1)) (hr : 0 < r)
    (ha : closedBall a r ⊆ ball (0 : ℂ) 1) :
    ∫ z in closedBall a r, F z = (π * r ^ 2) • F a := by
  let H := fun z : ℂ => F (a + z)
  have hm : MapsTo (fun z : ℂ => a + z) (closedBall 0 r) (ball 0 1) := by
    intro z hz
    exact ha (by simpa [mem_closedBall, dist_eq_norm] using hz)
  have hd : DifferentiableOn ℂ H (closedBall 0 r) := hf.comp (by fun_prop) hm
  have he : ∫ z in closedBall a r, F z = ∫ z in closedBall (0 : ℂ) r, H z := by
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall,
      ← integral_add_left_eq_self ((closedBall a r).indicator F) a]
    congr 1
    funext z
    simp [Set.indicator, H, mem_closedBall, dist_eq_norm]
  rw [he, integral_closedBall_eq_circleAverage hr.le hd.continuousOn]
  have h (t : ℝ) (ht : t ∈ uIcc 0 r) : t • circleAverage H 0 t = t • F a := by
    rw [uIcc_of_le hr.le] at ht
    have hc : DiffContOnCl ℂ H (ball 0 |t|) :=
      (hd.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_closedBall ((abs_of_nonneg ht.1).trans_le ht.2)))).diffContOnCl
    simp [hc.circleAverage, H]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_smul_const,
    integral_id, smul_smul]
  congr 1
  ring

/-- For `F` holomorphic on the open unit disk and `r > 0`, suppose the closed disk
of radius `r` about `a` lies in the open unit disk. The integral of `‖F‖²` on that
closed disk is at least `π r² ‖F(a)‖²`. -/
theorem disk_integral_norm_sq_lower (hf : DifferentiableOn ℂ F (ball 0 1)) (hr : 0 < r)
    (ha : closedBall a r ⊆ ball (0 : ℂ) 1) :
    π * r ^ 2 * ‖F a‖ ^ 2 ≤ ∫ z in closedBall a r, ‖F z‖ ^ 2 := by
  have hi := (hf.continuousOn.mono ha).norm
  have h1 := (hi.const_mul (2 * ‖F a‖)).integrableOn_compact (μ := volume)
    (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun z => ‖F z‖ ^ 2) (closedBall a r) :=
    (hi.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have h3 : IntegrableOn (fun _ => ‖F a‖ ^ 2) (closedBall a r) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have hb := setIntegral_mono_on h1 (h2.add h3) measurableSet_closedBall
    (fun z _ => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖F a‖ - ‖F z‖)])
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul, integral_add h2 h3, setIntegral_const, measureReal_def,
    Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, smul_eq_mul] at hb
  have h := norm_integral_le_integral_norm (μ := volume.restrict (closedBall a r)) F
  rw [disk_integral hf hr ha, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  change 2 * ‖F a‖ * _ ≤ _ + r ^ 2 * π * ‖F a‖ ^ 2 at hb
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (F a))]

private noncomputable def patch (a : ℂ) := closedBall a ((1 - ‖a‖) / 8)

private lemma patch_subset (hR : 1 / 2 ≤ R) (hR' : R < 1) (ha : ‖a‖ ≤ R ^ 2) :
    patch a ⊆ closedBall (0 : ℂ) R := by
  intro z hz
  rw [patch, mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_sub_norm_le z a]

private lemma patch_count (hf : DifferentiableOn ℂ F (ball 0 1)) (hR : 1 / 2 ≤ R)
    (hR' : R < 1) (hL : 0 < L) (s : Finset ℂ) (hd : (s : Set ℂ).PairwiseDisjoint patch)
    (hs : ∀ a ∈ s, ‖a‖ ≤ R ^ 2 ∧ 1 ≤ L * (1 - ‖a‖) * ‖F a‖) :
    (s.card : ℝ) ≤ 64 * L ^ 2 * ((∫ z in closedBall (0 : ℂ) R, ‖F z‖ ^ 2) / π) := by
  have hR2 : R ^ 2 < 1 := by nlinarith
  have hsub (a : ℂ) (ha : a ∈ s) := patch_subset hR hR' (hs a ha).1
  have hi : IntegrableOn (fun z => ‖F z‖ ^ 2) (closedBall (0 : ℂ) R) :=
    ((hf.continuousOn.mono (closedBall_subset_ball hR')).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have hb (a : ℂ) (ha : a ∈ s) :
      π ≤ 64 * L ^ 2 * ∫ z in patch a, ‖F z‖ ^ 2 := by
    have hp := sub_pos.mpr ((hs a ha).1.trans_lt hR2)
    have he := disk_integral_norm_sq_lower hf (by positivity : 0 < (1 - ‖a‖) / 8)
      ((hsub a ha).trans (closedBall_subset_ball hR'))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ zero_le_one (hs a ha).2 2) pi_pos.le]
  have hu : ⋃ a ∈ s, patch a ⊆ closedBall (0 : ℂ) R := iUnion₂_subset hsub
  have h := setIntegral_mono_set hi (Filter.Eventually.of_forall fun z => sq_nonneg _)
    (Filter.Eventually.of_forall hu)
  rw [integral_biUnion_finset s (s := patch) (fun _ _ => measurableSet_closedBall) hd
    (fun a ha => hi.mono_set (hsub a ha))] at h
  have hw := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hw
  rw [← mul_div_assoc, le_div_iff₀ pi_pos]
  exact hw.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- Let `F` be holomorphic on the open unit disk, `1/2 ≤ R < 1`, and `L > 0`.
There is a finite set of anchors `a` with `‖a‖ ≤ R²` such that each `z` with
`‖z‖ ≤ R²` and `L (1 - ‖z‖) ‖F(z)‖ ≥ 1` satisfies `‖z - a‖ ≤ (1 - ‖a‖) / 2`
for some anchor. Their number is at most `64 L² / π` times the integral of `‖F‖²`
on the closed disk of radius `R` about zero. -/
theorem exists_disk_energy_cover (hf : DifferentiableOn ℂ F (ball 0 1)) (hR : 1 / 2 ≤ R)
    (hR' : R < 1) (hL : 0 < L) :
    ∃ s : Finset ℂ, (s.card : ℝ) ≤ 64 * L ^ 2 *
        ((∫ z in closedBall (0 : ℂ) R, ‖F z‖ ^ 2) / π) ∧
      (∀ a ∈ s, ‖a‖ ≤ R ^ 2) ∧ ∀ z : ℂ, ‖z‖ ≤ R ^ 2 → 1 ≤ L * (1 - ‖z‖) * ‖F z‖ →
        ∃ a ∈ s, ‖z - a‖ ≤ (1 - ‖a‖) / 2 := by
  classical
  let good (z : ℂ) := ‖z‖ ≤ R ^ 2 ∧ 1 ≤ L * (1 - ‖z‖) * ‖F z‖
  let P (n : ℕ) := ∃ s : Finset ℂ, s.card = n ∧ (s : Set ℂ).PairwiseDisjoint patch ∧
    ∀ a ∈ s, good a
  obtain ⟨N, hN⟩ := exists_nat_gt (64 * L ^ 2 * ((∫ z in closedBall (0 : ℂ) R, ‖F z‖ ^ 2) / π))
  have h0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨s, hs, hd, hg⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨s, patch_count hf hR hR' hL s hd hg, fun a ha => (hg a ha).1, ?_⟩
  intro z hz hz'
  have hz1 : ‖z‖ < 1 := by nlinarith
  by_cases h : z ∈ s
  · exact ⟨z, h, by rw [sub_self, norm_zero]; linarith⟩
  have hnot : ¬∀ a ∈ s, Disjoint (patch z) (patch a) := by
    intro hall
    have hdis : (↑(insert z s : Finset ℂ) : Set ℂ).PairwiseDisjoint patch := by
      rw [Finset.coe_insert]
      exact hd.insert (fun a ha _ => hall a ha)
    have hgood : ∀ a ∈ insert z s, good a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact ⟨hz, hz'⟩
      · exact hg a ha
    have hlt := (patch_count hf hR hR' hL _ hdis hgood).trans_lt hN
    have hle : (insert z s).card < N := by exact_mod_cast hlt
    exact Nat.findGreatest_is_greatest (by rw [Finset.card_insert_of_notMem h, hs]; omega)
      hle.le (show P _ from ⟨_, rfl, hdis, hgood⟩)
  push Not at hnot
  obtain ⟨a, ha, he⟩ := hnot
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp he
  rw [patch, mem_closedBall, dist_eq_norm] at hx hx'
  refine ⟨a, ha, ?_⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub z x a, norm_sub_rev z x,
    norm_sub_norm_le a z, norm_sub_rev a z, (hg a ha).1]

end Complex
