/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Surface growth for the boundary injection problem

Flatten each boundary patch as in `BoundaryDrugInjectionDecay`, retaining the forward
Lipschitz estimate as well as the inverse one. The center of a measuring ball need not be
on the boundary. A point of the cap supplies a center in the tangent plane.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (surfaceMeasure)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

variable {n : ℕ} {Ω : Set (E n)}

private def CapBound (s : Set (E n)) : Prop :=
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (y : E n) (r : ℝ), 0 < r →
    Measure.hausdorffMeasure ((n : ℝ) - 1) (ball y r ∩ s) ≤ C * ENNReal.ofReal (r ^ (n - 1))

private theorem cap_of_chart {s t : Set (E n)} (P : Submodule ℝ (E n))
    (hd : Module.finrank ℝ P + 1 = n) {F G : E n → E n} {K L : ℝ≥0}
    (hF : LipschitzOnWith K F s) (hG : LipschitzOnWith L G t)
    (hp : ∀ x ∈ s, F x ∈ P) (ht : MapsTo F s t) (hi : LeftInvOn G F s) : CapBound s := by
  have hd' : (n : ℝ) - 1 = (Module.finrank ℝ P : ℝ) :=
    (eq_sub_of_add_eq (by exact_mod_cast hd)).symm
  have hn : 0 ≤ (n : ℝ) - 1 := by rw [hd']; positivity
  let H : Measure P := Measure.hausdorffMeasure (Module.finrank ℝ P)
  let m := Module.finrank ℝ P
  have hu : H (closedBall 0 1) < ∞ := (isCompact_closedBall _ _).measure_lt_top
  refine ⟨(L : ℝ≥0∞) ^ ((n : ℝ) - 1) * (ENNReal.ofReal ((K * 2 : ℝ) ^ m) *
    H (closedBall 0 1)), ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hn
      ENNReal.coe_ne_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu), ?_⟩
  intro y r hr
  rcases (ball y r ∩ s).eq_empty_or_nonempty with he | ⟨x, hx, hxs⟩
  · simp [he]
  let p : P := ⟨F x, hp x hxs⟩
  let B := Subtype.val '' closedBall p ((K * 2 : ℝ) * r)
  have hsub : ball y r ∩ s ⊆ G '' (t ∩ B) := by
    rintro z ⟨hz, hzs⟩
    refine ⟨F z, ⟨ht hzs, ⟨⟨F z, hp z hzs⟩, ?_, rfl⟩⟩, hi hzs⟩
    change dist (F z) (F x) ≤ (K * 2 : ℝ) * r
    rw [mul_assoc, two_mul]
    exact (hF.dist_le_mul z hzs x hxs).trans (mul_le_mul_of_nonneg_left
      ((dist_triangle_right z x y).trans (add_le_add (mem_ball.mp hz).le (mem_ball.mp hx).le))
      K.coe_nonneg)
  have hb : Measure.hausdorffMeasure ((n : ℝ) - 1) B =
      ENNReal.ofReal (((K * 2 : ℝ) * r) ^ m) * H (closedBall 0 1) := by
    have hv : Isometry (Subtype.val : P → E n) := fun _ _ => rfl
    unfold B
    rw [hd', hv.hausdorffMeasure_image (.inl (by positivity))]
    exact Measure.addHaar_closedBall' H p (by positivity)
  refine (measure_mono hsub).trans (((hG.mono inter_subset_left).hausdorffMeasure_image_le hn).trans
    ((mul_le_mul_right (measure_mono inter_subset_right) _).trans ?_))
  have hm : n - 1 = m := by rw [← hd, Nat.add_sub_cancel]
  rw [hb, hm, mul_pow, ENNReal.ofReal_mul (by positivity), mul_right_comm (ENNReal.ofReal _),
    ← mul_assoc]

private theorem cap_near (h : IsSmoothBoundedDomain Ω) (x : E n) (hx : x ∈ frontier Ω) :
    ∃ s ∈ 𝓝[frontier Ω] x, CapBound s := by
  obtain ⟨ρ, hρ, heq, hreg⟩ := h.exists_definingFunction
  have hz : ∀ y ∈ frontier Ω, ρ y = 0 := by
    rw [heq]
    exact frontier_lt_subset_eq hρ.continuous continuous_const
  let L := fderiv ℝ ρ x
  have hn : L.toLinearMap ≠ 0 := fun e => hreg x (hz x hx)
    (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
  obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hn 1
  change L u = 1 at hu
  let P := LinearMap.ker L.toLinearMap
  have hd : Module.finrank ℝ P + 1 = n := by
    simpa [E, P] using Module.Dual.finrank_ker_add_one_of_ne_zero hn
  let F := fun y => y + (ρ y - L y) • u
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (E n) : E n →L[ℝ] E n) x := by
    have hdρ : HasStrictFDerivAt ρ L x := hρ.hasStrictFDerivAt (by simp)
    have h0 := (hasStrictFDerivAt_id (𝕜 := ℝ) x).add ((hdρ.sub L.hasStrictFDerivAt).smul_const u)
    rw [sub_self, ContinuousLinearMap.zero_smulRight, add_zero] at h0
    exact h0
  obtain ⟨K, s, hs, hk⟩ := hF.exists_lipschitzOnWith
  obtain ⟨D, t, ht, hg⟩ := hF.to_localInverse.exists_lipschitzOnWith
  let G := HasStrictFDerivAt.localInverse F (ContinuousLinearEquiv.refl ℝ (E n)) x hF
  refine ⟨s ∩ (frontier Ω ∩ (F ⁻¹' t ∩ {z | G (F z) = z})), ?_,
    cap_of_chart P hd (hk.mono inter_subset_left) hg ?_ (fun _ hy => hy.2.2.1)
      (fun _ hy => hy.2.2.2)⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds hs) (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (inter_mem (hF.hasFDerivAt.continuousAt ht)
        hF.eventually_left_inverse)))
  · intro y hy
    change L (F y) = 0
    simp [F, hu, hz y hy.2.1]

private theorem cap_frontier (h : IsSmoothBoundedDomain Ω) : CapBound (frontier Ω) := by
  have hc := h.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  refine hc.induction_on ?_ ?_ ?_ (cap_near h)
  · exact ⟨0, by simp, by simp⟩
  · rintro s t hst ⟨C, hC, ht⟩
    exact ⟨C, hC, fun y r hr => (measure_mono (inter_subset_inter_right _ hst)).trans (ht y r hr)⟩
  · rintro s t ⟨C, hC, hs⟩ ⟨D, hD, ht⟩
    refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, fun y r hr => ?_⟩
    rw [inter_union_distrib_left, add_mul]
    exact (measure_union_le _ _).trans (add_le_add (hs y r hr) (ht y r hr))

/-- For a smooth bounded domain in dimension `n`, the boundary measure is finite and
is bounded on every ball of radius `r > 0` by a fixed nonnegative multiple of `r^(n-1)`.
The exponent uses natural subtraction, including when the frontier is empty. -/
public theorem surface_bound (h : IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : E n) (r : ℝ), 0 < r →
      (surfaceMeasure Ω).real (ball y r) ≤ C * r ^ (n - 1) := by
  obtain ⟨C, hC, hb⟩ := cap_frontier h
  obtain ⟨R, hR⟩ := h.isBounded.closure.subset_ball 0
  have hle : Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier Ω) < ∞ := by
    refine lt_of_le_of_lt (measure_mono (show frontier Ω ⊆ ball 0 (max R 1) ∩ frontier Ω from
      subset_inter ((frontier_subset_closure.trans hR).trans (ball_subset_ball (le_max_left _ _)))
        Subset.rfl)) ?_
    exact (hb 0 _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).trans_lt
      (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
  unfold surfaceMeasure
  refine ⟨⟨?_⟩, ?_⟩
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hle
  · generalize ENNReal.ofReal _ = a
    refine ⟨a.toReal * C.toReal, by positivity, fun y r hr => ?_⟩
    rw [measureReal_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
      ENNReal.toReal_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top).ne (hb y r hr)

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
