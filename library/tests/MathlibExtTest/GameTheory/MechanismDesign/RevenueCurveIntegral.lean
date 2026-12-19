/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Examples of positive virtual mass

* **Atom with a positive tail.** The triangle `tri q = min (2q) (2(1-q)/3)` has `tri 0 = 0` and
  maximum `1/2` at `1/4`. Its virtual value is the atom `2` with probability `1/4`; elsewhere it
  is negative. The positive virtual tail integrates to `1/2`, which is `2 · 1/4`. The quantile
  form gives the same value.
* **Zero cut, endpoint mass.** The curve `1 - q` is maximized at `0`, where it equals its limiting
  revenue `1`. Its positive virtual tail integrates to `0`.
* **Controls.** The identity needs a maximizer: at the quantile `1/8` of the triangle the right
  side would be `1/4`, not `1/2`. It also needs the endpoint term: for `1 - q` the tail integral
  `0` falls short of the maximum `1`.
* **Signed endpoint.** Lowering the triangle by `1/4` leaves the positive-tail integral equal to
  `1/2`. Its endpoint is `-1/4`, while all prices at least `2` earn zero. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- The triangle curve `min(2q, 2(1-q)/3)` peaks at `1/2` when `q = 1/4`. Its right slope on
`(0, 1/4)` is `2`. -/
noncomputable def tri (q : ℝ) : ℝ := min (2 * q) (2 * (1 - q) / 3)

lemma tri_concave : ConcaveOn ℝ (Icc 0 1) tri := by
  refine ConcaveOn.inf ?_ ?_ <;> refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩ <;>
    simp only [smul_eq_mul] <;> (have : b = 1 - a := by linarith) <;> subst this <;> ring

lemma tri_continuous : ContinuousOn tri (Icc 0 1) :=
  ContinuousOn.inf (by fun_prop) (by fun_prop)

lemma tri_zero : tri 0 = 0 := by
  unfold tri
  rw [min_eq_left (show (2 : ℝ) * 0 ≤ 2 * (1 - 0) / 3 by norm_num)]
  norm_num

lemma tri_quarter : tri (1 / 4) = 1 / 2 := by
  unfold tri
  rw [min_eq_left (show (2 : ℝ) * (1 / 4) ≤ 2 * (1 - 1 / 4) / 3 by norm_num)]
  norm_num

lemma tri_le : ∀ x ∈ Icc (0 : ℝ) 1, tri x ≤ tri (1 / 4) := by
  intro x _
  rw [tri_quarter]
  unfold tri
  rcases le_total x (1 / 4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma quarter_mem : (1 / 4 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩

/-! ### An atom with a positive tail -/

example : ∫ x in Ioi 0, (virtualLaw tri).real (Ici x) = 1 / 2 := by
  have h := add_integral_virtualLaw_real_Ici_eq tri_concave tri_continuous quarter_mem tri_le
  rw [tri_zero, tri_quarter] at h
  linarith

example : ∫ u in Ioc 0 1, max (rightSlope tri u) 0 = 1 / 2 := by
  rw [(integral_max_rightSlope tri_concave tri_continuous quarter_mem tri_le).2, tri_quarter,
    tri_zero]
  norm_num

-- The flat piece `∂₊tri = 2` on `(0, 1/4)` is the atom: `Pr[Φ ≥ 2] ≥ 1/4`.
example : 1 / 4 ≤ (virtualLaw tri).real (Ici 2) := by
  rw [virtualLaw_real_Ici tri_concave]
  refine le_virtualQuantile_of_flat le_rfl (by norm_num) (by norm_num) fun u hu => ?_
  have heq : tri =ᶠ[𝓝[Ioi u] u] fun q => 2 * q := by
    filter_upwards [Ioo_mem_nhdsGT hu.2] with q hq
    exact min_eq_left (by linarith [hq.2])
  have hpt : tri u = 2 * u := min_eq_left (by linarith [hu.2])
  change derivWithin tri (Ioi u) u = 2
  rw [heq.derivWithin_eq hpt]
  exact ((hasDerivAt_id' u).const_mul 2).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi u) |>.trans (by ring)

/-! ### Zero cut: all revenue is endpoint mass -/

lemma oneSub_concave : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => 1 - q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]; have : b = 1 - a := by linarith
    subst this; ring)⟩

lemma oneSub_le : ∀ x ∈ Icc (0 : ℝ) 1, (fun q : ℝ => 1 - q) x ≤ (fun q : ℝ => 1 - q) 0 :=
  fun x hx => show 1 - x ≤ 1 - 0 by linarith [hx.1]

example : ∫ x in Ioi 0, (virtualLaw (fun q : ℝ => 1 - q)).real (Ici x) = 0 := by
  have h := add_integral_virtualLaw_real_Ici_eq oneSub_concave (by fun_prop)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) oneSub_le
  linarith

/-! ### Controls -/

-- At the non-maximizing quantile `1/8` the identity fails: `tri (1/8) = 1/4 ≠ 1/2`.
example : tri 0 + ∫ x in Ioi 0, (virtualLaw tri).real (Ici x) ≠ tri (1 / 8) := by
  have h := add_integral_virtualLaw_real_Ici_eq tri_concave tri_continuous quarter_mem tri_le
  have h8 : tri (1 / 8) = 1 / 4 := by
    unfold tri
    rw [min_eq_left (show (2 : ℝ) * (1 / 8) ≤ 2 * (1 - 1 / 8) / 3 by norm_num)]
    norm_num
  rw [h, tri_quarter, h8]
  norm_num

-- Without the endpoint term the identity fails: the tail of `1 - q` integrates to `0`, short of
-- the maximum `1`.
example : ∫ x in Ioi 0, (virtualLaw (fun q : ℝ => 1 - q)).real (Ici x) ≠ 1 := by
  have h := add_integral_virtualLaw_real_Ici_eq oneSub_concave (by fun_prop)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) oneSub_le
  intro h'
  linarith

/-! ### Signed endpoint: an integral identity need not be a high-price revenue limit -/

private noncomputable def shiftedTri (u : ℝ) : ℝ := tri u - 1 / 4

private lemma shiftedTri_continuous : ContinuousOn shiftedTri (Icc 0 1) :=
  tri_continuous.sub continuousOn_const

private lemma shiftedTri_concave : ConcaveOn ℝ (Icc 0 1) shiftedTri :=
  tri_concave.sub (convexOn_const _ (convex_Icc 0 1))

private lemma shiftedTri_revenue_zero {p : ℝ} (hp : 2 ≤ p) :
    p * (valueLaw shiftedTri).real (Ici p) = 0 := by
  have hset : (fun u : ℝ => shiftedTri u / u) ⁻¹' Ici p ∩ Ioc 0 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro u hu
    obtain ⟨huv, hu0, _⟩ := hu
    have hval : shiftedTri u < 2 * u := by
      unfold shiftedTri tri
      linarith [min_le_left (2 * u) (2 * (1 - u) / 3)]
    exact (not_le_of_gt ((div_lt_iff₀ hu0).2 hval)) (hp.trans huv)
  have hae : AEMeasurable (fun u => shiftedTri u / u) quantileLaw :=
    ContinuousOn.aemeasurable ((shiftedTri_continuous.mono Ioc_subset_Icc_self).div
      continuousOn_id (fun _ hu => hu.1.ne')) measurableSet_Ioc
  rw [measureReal_def, valueLaw, Measure.map_apply_of_aemeasurable hae measurableSet_Ici,
    quantileLaw, Measure.restrict_apply' measurableSet_Ioc, hset]
  simp

/-- The shifted triangle has endpoint `-1/4` and maximum `1/4`. Its positive virtual tail
still integrates to `1/2`, but every price at least `2` earns zero. -/
example : shiftedTri 0 = -(1 / 4) ∧ shiftedTri (1 / 4) = 1 / 4 ∧
    (∫ x in Ioi 0, (virtualLaw shiftedTri).real (Ici x)) = 1 / 2 ∧
    ∀ p : ℝ, 2 ≤ p → p * (valueLaw shiftedTri).real (Ici p) = 0 := by
  have h0 : shiftedTri 0 = -(1 / 4) := by norm_num [shiftedTri, tri_zero]
  have hq : shiftedTri (1 / 4) = 1 / 4 := by norm_num [shiftedTri, tri_quarter]
  have hm : ∀ u ∈ Icc 0 1, shiftedTri u ≤ shiftedTri (1 / 4) :=
    fun u hu => sub_le_sub_right (tri_le u hu) _
  have hi := add_integral_virtualLaw_real_Ici_eq shiftedTri_concave shiftedTri_continuous
    quarter_mem hm
  rw [h0, hq] at hi
  exact ⟨h0, hq, by linarith, fun _ hp => shiftedTri_revenue_zero hp⟩
