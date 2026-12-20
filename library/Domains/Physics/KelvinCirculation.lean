/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

/-! # Kelvin's circulation theorem -/

open Set Filter Metric Function MeasureTheory
open scoped Topology Manifold

namespace WantedExt.Physics

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Localize a vector field near a compact trajectory without changing its first derivatives there.
private lemma cutoffField {V : E → E} {U K : Set E} (hU : IsOpen U)
    (hV : ContDiffOn ℝ 1 V U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (F : E → E) (N : Set E), ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ EqOn F V N := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨b, hb, -, hbs, hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := r) (E := K)) (isClosed_cthickening (δ := r / 2) (E := K))
    (cthickening_subset_thickening' hr (half_lt_self hr) K)
  have hbs' : tsupport b ⊆ cthickening r K := by
    rw [tsupport, hbs]
    exact closure_thickening_subset_cthickening _ _
  refine ⟨b • V, thickening (r / 2) K, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, ?_,
    isOpen_thickening,
    self_subset_thickening (half_pos hr) _,
    (thickening_subset_cthickening_of_le (half_le_self hr.le) K).trans hrU,
    fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ tsupport b
    · exact hb.contDiffAt.smul (hV.contDiffAt (hU.mem_nhds (hrU (hbs' hx))))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · exact (show HasCompactSupport b from
      hK.cthickening.of_isClosed_subset (isClosed_tsupport b) hbs').smul_right
  · simp [(hb1 x).mp (thickening_subset_cthickening _ _ hx)]

-- The cutoff field has a complete flow. Its derivative in the initial point solves the
-- variational equation, with the operator jointly continuous in time and initial point.
private lemma completeFlow {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (t₀ : ℝ) :
    ∃ (Y : ℝ × E → E) (W : ℝ × E → E →L[ℝ] E), Continuous Y ∧ Continuous W ∧
      (∀ x, Y (t₀, x) = x) ∧ (∀ t x, HasDerivAt (fun u ↦ Y (u, x)) (F (Y (t, x))) t) ∧
      (∀ t x, HasFDerivAt (fun y ↦ Y (t, y)) (W (t, x)) x) ∧
      ∀ t x d, HasDerivAt (fun u ↦ W (u, x) d) (fderiv ℝ F (Y (t, x)) (W (t, x) d)) t := by
  let v : (x : E) → TangentSpace 𝓘(ℝ, E) x := F
  have hv := (contMDiff_vectorSpace_iff_contDiff (V := v)).mpr hF
  let Y : ℝ × E → E := fun q ↦ maximalMIntegralCurve v q.2 (q.1 - t₀)
  have hY₀ (x : E) : Y (t₀, x) = x := by simp [Y, maximalMIntegralCurve_zero]
  have hY (t : ℝ) (x : E) : HasDerivAt (fun u ↦ Y (u, x)) (F (Y (t, x))) t := by
    have h := isMIntegralCurveOn_maximalMIntegralCurve hv x
    rw [maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport hv hc x] at h
    have hd : HasDerivAt (maximalMIntegralCurve v x) (F (Y (t, x))) (t - t₀) :=
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (h (t - t₀) trivial)).hasFDerivAt univ_mem
    simpa [Y, Function.comp_def] using hd.scomp t ((hasDerivAt_id t).sub_const t₀)
  have hsol (x : E) (_ : x ∈ (univ : Set E)) :
      IsIntegralCurveOn (fun t ↦ Y (t, x)) (fun _ ↦ F) univ :=
    fun t _ ↦ (hY t x).hasDerivWithinAt
  have hm : MapsTo Y ((univ : Set ℝ) ×ˢ (univ : Set E)) univ := mapsTo_univ _ _
  have hi (x : E) (_ : x ∈ (univ : Set E)) := hY₀ x
  have hW (t : ℝ) (x : E) := ODE.hasFDerivAt_solutions_initial isOpen_univ isOpen_univ isOpen_univ
    ordConnected_univ hF.contDiffOn hm hi hsol (mem_univ t₀) (mem_univ t) (mem_univ x)
  refine ⟨Y, _, ?_, ?_, hY₀, hY, hW, fun t x d ↦ ?_⟩
  · simpa using ODE.continuousOn_solutions_of_contDiffOn isOpen_univ isOpen_univ ordConnected_univ
      hF.contDiffOn hm hi hsol (mem_univ t₀)
  · simpa using ODE.continuousOn_linearSolutionOperator_solutions isOpen_univ isOpen_univ
      isOpen_univ ordConnected_univ hF.contDiffOn hm hi hsol (mem_univ t₀)
  · simpa only [fun u ↦ (hW u x).fderiv] using
      ODE.hasDerivAt_fderiv_solutions_apply isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
        hF.contDiffOn hm hi hsol (mem_univ t₀) (mem_univ t) (mem_univ x) d

-- Uniqueness also compares paths at the endpoints of a closed time interval.
omit [FiniteDimensional ℝ E] in
private lemma pathUnique {V : E → E} {U : Set E} {t₀ t : ℝ} {f g : ℝ → E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hf : IsIntegralCurveOn f (fun _ ↦ V) (uIcc t₀ t))
    (hg : IsIntegralCurveOn g (fun _ ↦ V) (uIcc t₀ t))
    (hfU : MapsTo f (uIcc t₀ t) U) (hgU : MapsTo g (uIcc t₀ t) U) (he : f t₀ = g t₀) :
    EqOn f g (uIcc t₀ t) := by
  let K := f '' uIcc t₀ t ∪ g '' uIcc t₀ t
  have hK : IsCompact K := (isCompact_uIcc.image_of_continuousOn hf.continuousOn).union
    (isCompact_uIcc.image_of_continuousOn hg.continuousOn)
  obtain ⟨L, hL⟩ := ((hV.locallyLipschitzOn_of_isOpen hU).mono
    (union_subset hfU.image_subset hgU.image_subset)).exists_lipschitzOnWith_of_compact hK
  have hfk {u} (hu : u ∈ uIcc t₀ t) : f u ∈ K := Or.inl (mem_image_of_mem _ hu)
  have hgk {u} (hu : u ∈ uIcc t₀ t) : g u ∈ K := Or.inr (mem_image_of_mem _ hu)
  rcases le_total t₀ t with ht | ht
  · rw [uIcc_of_le ht] at *
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hL) hf.continuousOn
      (fun _ hu ↦ (hf _ (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun _ hu ↦ hfk (Ico_subset_Icc_self hu)) hg.continuousOn
      (fun _ hu ↦ (hg _ (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun _ hu ↦ hgk (Ico_subset_Icc_self hu)) he
  · rw [uIcc_of_ge ht] at *
    exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hL) hf.continuousOn
      (fun _ hu ↦ (hf _ (Ioc_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hu))
      (fun _ hu ↦ hfk (Ioc_subset_Icc_self hu)) hg.continuousOn
      (fun _ hu ↦ (hg _ (Ioc_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hu))
      (fun _ hu ↦ hgk (Ioc_subset_Icc_self hu)) he

-- First localize around a single particle. Its cutoff flow stays in the region of agreement
-- for all nearby initial labels, uniformly over the compact time interval.
private lemma pathFamilyContinuous {V : E → E} {U : Set E} {T t₀ : ℝ} {S : Set ℝ}
    {Z : ℝ × ℝ → E} {g : ℝ → E} (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U)
    (hg : ContinuousOn g S) (hZ₀ : ∀ s ∈ S, Z (t₀, s) = g s)
    (hZ : ∀ s ∈ S, IsIntegralCurveOn (fun u ↦ Z (u, s)) (fun _ ↦ V) (uIcc t₀ T))
    (hm : MapsTo Z (uIcc t₀ T ×ˢ S) U) : ContinuousOn Z (uIcc t₀ T ×ˢ S) := by
  rintro ⟨t, s⟩ ⟨ht, hs⟩
  let K := (fun u ↦ Z (u, s)) '' uIcc t₀ T
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn (hZ s hs).continuousOn
  obtain ⟨F, N, hF, hc, hN, hKN, hNU, hFV⟩ := cutoffField hU hV hK
    (image_subset_iff.mpr fun u hu ↦ hm ⟨hu, hs⟩)
  obtain ⟨Y, -, hYc, -, hY₀, hY, -⟩ := completeFlow hF hc t₀
  have hzs (u) (hu : u ∈ uIcc t₀ T) : Z (u, s) ∈ N := hKN (mem_image_of_mem _ hu)
  have he : EqOn (fun u ↦ Y (u, g s)) (fun u ↦ Z (u, s)) (uIcc t₀ T) :=
    pathUnique isOpen_univ hF.contDiffOn (fun u _ ↦ (hY u _).hasDerivWithinAt)
      (fun u hu ↦ (hZ s hs u hu).congr_deriv (hFV (hzs u hu)).symm)
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      ((hY₀ _).trans (hZ₀ s hs).symm)
  obtain ⟨A, B, -, hB, hA, hsB, hAB⟩ := generalized_tube_lemma isCompact_uIcc
    (isCompact_singleton (x := g s)) (hN.preimage hYc) (by
      rintro ⟨u, x⟩ ⟨hu, rfl⟩
      change Y (u, g s) ∈ N
      rw [show Y (u, g s) = Z (u, s) from he hu]
      exact hzs u hu)
  let P : ℝ × ℝ → E := fun q ↦ Y (q.1, g q.2)
  have hPc : ContinuousOn P (uIcc t₀ T ×ˢ S) := hYc.comp_continuousOn
    (continuousOn_fst.prodMk (hg.comp continuousOn_snd mapsTo_snd_prod))
  apply (hPc (t, s) ⟨ht, hs⟩).congr_of_eventuallyEq _
  · exact he ht |>.symm
  · have hev : ∀ᶠ q in 𝓝[uIcc t₀ T ×ˢ S] (t, s), g q.2 ∈ B :=
      (hg.comp continuousOn_snd mapsTo_snd_prod (t, s) ⟨ht, hs⟩) (hB.mem_nhds (hsB rfl))
    filter_upwards [hev, self_mem_nhdsWithin] with q hqB hq
    have hNb (u) (hu : u ∈ uIcc t₀ T) : Y (u, g q.2) ∈ N := hAB ⟨hA hu, hqB⟩
    exact pathUnique hU hV (hZ q.2 hq.2)
      (fun u hu ↦ ((hY u _).congr_deriv (hFV (hNb u hu))).hasDerivWithinAt)
      (fun _ hu ↦ hm ⟨hu, hq.2⟩) (fun u hu ↦ hNU (hNb u hu))
      ((hZ₀ _ hq.2).trans (hY₀ _).symm) hq.1

-- On a smooth arc the material tangent is the initial tangent transported by the
-- variational equation. Cut off once around the whole compact family of trajectories.
private lemma arcTangent {V : E → E} {U : Set E} {T t₀ a b : ℝ}
    {Z : ℝ × ℝ → E} {g : ℝ → E} (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (hZ₀ : ∀ s ∈ Icc a b, Z (t₀, s) = g s)
    (hZ : ∀ s ∈ Icc a b, IsIntegralCurveOn (fun u ↦ Z (u, s)) (fun _ ↦ V) (uIcc t₀ T))
    (hm : MapsTo Z (uIcc t₀ T ×ˢ Icc a b) U) (hZc : ContinuousOn Z (uIcc t₀ T ×ˢ Icc a b)) :
    ∃ B : ℝ × ℝ → E, ContinuousOn B (uIcc t₀ T ×ˢ Icc a b) ∧
      ∀ t ∈ uIcc t₀ T, ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun r ↦ Z (t, r)) (B (t, s)) (Icc a b) s ∧
        HasDerivWithinAt (fun u ↦ B (u, s)) (fderiv ℝ V (Z (t, s)) (B (t, s))) (uIcc t₀ T) t := by
  obtain ⟨F, N, hF, hc, hN, hKN, -, hFV⟩ := cutoffField hU hV
    ((isCompact_uIcc.prod isCompact_Icc).image_of_continuousOn hZc) hm.image_subset
  obtain ⟨Y, W, -, hWc, hY₀, hY, hDY, hDW⟩ := completeFlow hF hc t₀
  have hN' {t s} (ht : t ∈ uIcc t₀ T) (hs : s ∈ Icc a b) : Z (t, s) ∈ N :=
    hKN (mem_image_of_mem _ ⟨ht, hs⟩)
  have he {s} (hs : s ∈ Icc a b) : EqOn (fun u ↦ Z (u, s)) (fun u ↦ Y (u, g s)) (uIcc t₀ T) :=
    pathUnique isOpen_univ hF.contDiffOn
      (fun u hu ↦ (hZ s hs u hu).congr_deriv (hFV (hN' hu hs)).symm)
      (fun u _ ↦ (hY u _).hasDerivWithinAt) (mapsTo_univ _ _) (mapsTo_univ _ _)
      ((hZ₀ _ hs).trans (hY₀ _).symm)
  let d := derivWithin g (Icc a b)
  refine ⟨fun q ↦ W (q.1, g q.2) (d q.2), ?_, fun t ht s hs ↦ ⟨?_, ?_⟩⟩
  · exact (hWc.comp_continuousOn (continuousOn_fst.prodMk
      (hg.continuousOn.comp continuousOn_snd mapsTo_snd_prod))).clm_apply
      ((hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp
        continuousOn_snd mapsTo_snd_prod)
  · exact ((hDY t (g s)).comp_hasDerivWithinAt s
      ((hg.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).congr
        (fun r hr ↦ he hr ht) (he hs ht)
  · have hf' := (hFV.eventuallyEq_of_mem (hN.mem_nhds (hN' ht hs))).fderiv_eq (𝕜 := ℝ)
    have he' : Z (t, s) = Y (t, g s) := he hs ht
    rw [← hf', he']
    exact (hDW t (g s) (d s)).hasDerivWithinAt

end Flow

-- Integrate the same continuous mixed derivative in the two orders. No ordinary
-- derivative at a time endpoint or at a corner of the loop is needed.
private lemma boxBalance {L H D : ℝ × ℝ → ℝ} {t₀ T a b : ℝ} (hab : a ≤ b)
    (hL : ContinuousOn L (uIcc t₀ T ×ˢ Icc a b)) (hH : ContinuousOn H (uIcc t₀ T ×ˢ Icc a b))
    (hD : ContinuousOn D (uIcc t₀ T ×ˢ Icc a b))
    (hLt : ∀ t ∈ uIcc t₀ T, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun u ↦ L (u, s)) (D (t, s)) (uIcc t₀ T) t)
    (hHs : ∀ t ∈ uIcc t₀ T, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun r ↦ H (t, r)) (D (t, s)) (Icc a b) s) :
    (∫ s in a..b, L (T, s)) - (∫ s in a..b, L (t₀, s)) =
      (∫ u in t₀..T, H (u, b)) - (∫ u in t₀..T, H (u, a)) := by
  have alongS {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (uIcc t₀ T ×ˢ Icc a b))
      {u} (hu : u ∈ uIcc t₀ T) : ContinuousOn (fun s ↦ f (u, s)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hu, hs⟩
  have alongT {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (uIcc t₀ T ×ˢ Icc a b))
      {s} (hs : s ∈ Icc a b) : ContinuousOn (fun u ↦ f (u, s)) (uIcc t₀ T) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hu ↦ ⟨hu, hs⟩
  rw [← intervalIntegral.integral_sub (alongS hL right_mem_uIcc).intervalIntegrable
    (alongS hL left_mem_uIcc).intervalIntegrable, ← intervalIntegral.integral_sub
    (alongT hH (right_mem_Icc.mpr hab)).intervalIntegrable
    (alongT hH (left_mem_Icc.mpr hab)).intervalIntegrable]
  calc
    _ = ∫ s in a..b, ∫ u in t₀..T, D (u, s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right (alongT hL hs) (fun u hu ↦
        ((hLt u (Ioo_subset_Icc_self hu) s hs).hasDerivAt
          (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt)
        (alongT hD hs).intervalIntegrable).symm
    _ = ∫ u in t₀..T, ∫ s in a..b, D (u, s) := by
      symm
      apply intervalIntegral_intervalIntegral_swap
      exact (hD.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
        (prod_mono uIoc_subset_uIcc ((uIcc_of_le hab) ▸ uIoc_subset_uIcc))
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (uIcc_of_le hab ▸ alongS hH hu)
        (fun s hs ↦ (hHs u hu s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        (alongS hD hu).intervalIntegrable

section Circulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Balance on one smooth arc, with a force potential P. The time derivative of the
-- circulation density is the label derivative of kinetic energy minus P.
private lemma arcBalance {w : E × ℝ → E} {P : E × ℝ → ℝ} {O : Set (E × ℝ)}
    {t₀ T a b : ℝ} {C : ℝ → ℝ → E} {g : ℝ → E} (hO : IsOpen O)
    (hw : ContDiffOn ℝ 1 w O) (hP : ContDiffOn ℝ 1 P O)
    (he : ∀ z ∈ O, ∀ d : E, inner ℝ (fderiv ℝ w z (w z, 1)) d = -fderiv ℝ P z (d, 0))
    (hab : a < b) (hab' : Icc a b ⊆ Icc (0 : ℝ) 1) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hC₀ : ∀ s ∈ Icc a b, C t₀ s = g s)
    (hC : ∀ s ∈ Icc a b, ∀ u ∈ uIcc t₀ T,
      HasDerivWithinAt (fun t ↦ C t s) (w (C u s, u)) (uIcc t₀ T) u)
    (hm : ∀ u ∈ uIcc t₀ T, ∀ s ∈ Icc a b, (C u s, u) ∈ O)
    (hZc : ContinuousOn (fun q : ℝ × ℝ ↦ (C q.1 q.2, q.1)) (uIcc t₀ T ×ˢ Icc a b)) :
    let L := fun t s ↦ inner ℝ (w (C t s, t)) (derivWithin (C t) (Icc 0 1) s)
    let H := fun t s ↦ inner ℝ (w (C t s, t)) (w (C t s, t)) / 2 - P (C t s, t)
    IntervalIntegrable (L t₀) volume a b ∧ IntervalIntegrable (L T) volume a b ∧
      (∫ s in a..b, L T s) - (∫ s in a..b, L t₀ s) =
        (∫ t in t₀..T, H t b) - (∫ t in t₀..T, H t a) := by
  let Z : ℝ × ℝ → E × ℝ := fun q ↦ (C q.1 q.2, q.1)
  let V : E × ℝ → E × ℝ := fun z ↦ (w z, 1)
  let R := uIcc t₀ T ×ˢ Icc a b
  have hV : ContDiffOn ℝ 1 V O := hw.prodMk contDiffOn_const
  have hZ₀ (s) (hs : s ∈ Icc a b) : Z (t₀, s) = (g s, t₀) := by simp [Z, hC₀ s hs]
  have hZ (s) (hs : s ∈ Icc a b) : IsIntegralCurveOn (fun t ↦ Z (t, s)) (fun _ ↦ V) (uIcc t₀ T) :=
    fun t ht ↦ (hC s hs t ht).prodMk (hasDerivWithinAt_id _ _)
  have hZO : MapsTo Z R O := fun _ hq ↦ hm _ hq.1 _ hq.2
  obtain ⟨B, hBc, hB⟩ := arcTangent hO hV hab (hg.prodMk contDiffOn_const) hZ₀ hZ hZO hZc
  let l : ℝ × ℝ → ℝ := fun q ↦ inner ℝ (w (Z q)) (B q).1
  let H : ℝ × ℝ → ℝ := fun q ↦ inner ℝ (w (Z q)) (w (Z q)) / 2 - P (Z q)
  let D : ℝ × ℝ → ℝ := fun q ↦ inner ℝ (w (Z q)) (fderiv ℝ w (Z q) (B q)) +
    inner ℝ (fderiv ℝ w (Z q) (V (Z q))) (B q).1
  have hwc := hw.continuousOn.comp hZc hZO
  have hdc := (hw.continuousOn_fderiv_of_isOpen hO le_rfl).comp hZc hZO
  have hl : ContinuousOn l R := hwc.inner hBc.fst
  have hcH : ContinuousOn H R := ((hwc.inner hwc).div_const 2).sub (hP.continuousOn.comp hZc hZO)
  have hcD : ContinuousOn D R := (hwc.inner (hdc.clm_apply hBc)).add
    ((hdc.clm_apply (hV.continuousOn.comp hZc hZO)).inner hBc.fst)
  have hDw {q} (hq : q ∈ R) := ((hw.differentiableOn one_ne_zero (Z q) (hZO hq)).differentiableAt
    (hO.mem_nhds (hZO hq))).hasFDerivAt
  have hbalance := boxBalance hab.le hl hcH hcD (fun t ht s hs ↦ by
    let q := (t, s)
    have hdw := hDw (show q ∈ R from ⟨ht, hs⟩)
    have hfirst := hdw.comp_hasDerivWithinAt (f := fun u ↦ Z (u, s)) t (hZ s hs t ht)
    have hsecond := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hB t ht s hs).2
    have hDF : fderiv ℝ V (Z q) = (fderiv ℝ w (Z q)).prod 0 :=
      (hdw.prodMk (hasFDerivAt_const (1 : ℝ) (Z q))).fderiv
    simpa [l, D, Function.comp_def, hDF, q] using hfirst.inner ℝ hsecond) (fun t ht s hs ↦ by
    let q := (t, s)
    have hq : q ∈ R := ⟨ht, hs⟩
    have hz' := (hB t ht s hs).1
    have hv' := (hDw hq).comp_hasDerivWithinAt s hz'
    have hDP := ((hP.contDiffAt (hO.mem_nhds (hZO hq))).differentiableAt one_ne_zero).hasFDerivAt
    have hp' := hDP.comp_hasDerivWithinAt s hz'
    have hd₀ : (B q).2 = 0 := by
      have hd := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt s hz'
      simpa [Z, Function.comp_def, q] using (hd.derivWithin (uniqueDiffOn_Icc hab s hs)).symm
    have hforce := he (Z q) (hZO hq) (B q).1
    rw [← hd₀, Prod.mk.eta] at hforce
    apply (((hv'.inner ℝ hv').div_const 2).sub hp').congr_deriv
    change (inner ℝ (w (Z q)) (fderiv ℝ w (Z q) (B q)) +
      inner ℝ (fderiv ℝ w (Z q) (B q)) (w (Z q))) / 2 - fderiv ℝ P (Z q) (B q) =
      inner ℝ (w (Z q)) (fderiv ℝ w (Z q) (B q)) + inner ℝ (fderiv ℝ w (Z q) (w (Z q), 1)) (B q).1
    rw [real_inner_comm (fderiv ℝ w (Z q) (B q)) (w (Z q)), hforce]
    ring)
  have hslice {t} (ht : t ∈ uIcc t₀ T) : IntervalIntegrable (fun s ↦ l (t, s)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hl.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩
  have heq {t} (ht : t ∈ uIcc t₀ T) : EqOn (fun s ↦ l (t, s))
      (fun s ↦ inner ℝ (w (C t s, t)) (derivWithin (C t) (Icc 0 1) s)) (uIoo a b) := by
    rw [uIoo_of_le hab.le]
    intro s hs
    have hd := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hB t ht s (Ioo_subset_Icc_self hs)).1
    have hc : HasDerivAt (C t) (B (t, s)).1 s := hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact congrArg (inner ℝ (w (C t s, t))) (hc.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s (hab' (Ioo_subset_Icc_self hs)))).symm
  refine ⟨(hslice left_mem_uIcc).congr_uIoo (heq left_mem_uIcc),
    (hslice right_mem_uIcc).congr_uIoo (heq right_mem_uIcc), ?_⟩
  simpa only [← intervalIntegral.integral_congr_uIoo (heq right_mem_uIcc),
    ← intervalIntegral.integral_congr_uIoo (heq left_mem_uIcc)] using hbalance

-- Add the balances over adjacent arcs. The endpoint terms telescope even when the
-- derivatives on opposite sides of a corner do not agree.
private lemma joinArcs {f g A : ℝ → ℝ} {n : ℕ} (a : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, IntervalIntegrable f volume (a i.castSucc) (a i.succ) ∧
      IntervalIntegrable g volume (a i.castSucc) (a i.succ) ∧
      (∫ s in a i.castSucc..a i.succ, g s) - (∫ s in a i.castSucc..a i.succ, f s) =
        A (a i.succ) - A (a i.castSucc)) :
    IntervalIntegrable f volume (a 0) (a (Fin.last n)) ∧
      IntervalIntegrable g volume (a 0) (a (Fin.last n)) ∧
      (∫ s in a 0..a (Fin.last n), g s) - (∫ s in a 0..a (Fin.last n), f s) =
        A (a (Fin.last n)) - A (a 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hf, hg, he⟩ := ih (fun i ↦ a i.castSucc) (fun i ↦ h i.castSucc)
    obtain ⟨hf', hg', he'⟩ := h (Fin.last n)
    simp only [Fin.castSucc_zero, Fin.succ_last] at hf hg he hf' hg' he'
    refine ⟨hf.trans hf', hg.trans hg', ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hg hg',
      ← intervalIntegral.integral_add_adjacent_intervals hf hf']
    exact (add_sub_add_comm ..).trans ((congrArg₂ (· + ·) he he').trans (by abel))

-- Restrict the space-time derivative to a fixed time slice.
omit [FiniteDimensional ℝ E] in
private lemma spatialPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {t : ℝ} {f : E × ℝ → F} (hf : DifferentiableAt ℝ f (x, t)) (y : E) :
    fderiv ℝ (fun z ↦ f (z, t)) x y = fderiv ℝ f (x, t) (y, 0) := by
  have hd := (hf.hasFDerivAt.comp (f := fun z : E ↦ (z, t)) x (hasFDerivAt_prodMk_left x t)).fderiv
  exact DFunLike.congr_fun hd y

end Circulation

local notation "Space" => EuclideanSpace ℝ (Fin 3)

-- Testing Euler's momentum equation against a spatial direction gives the work done
-- per unit volume by pressure and the body force.
private lemma spacetimeMomentum {w : Space × ℝ → Space} {p φ : Space × ℝ → ℝ} {x : Space} {t ρ : ℝ}
    (hρ : 0 < ρ) (hw : DifferentiableAt ℝ w (x, t)) (hp : DifferentiableAt ℝ p (x, t))
    (hφ : DifferentiableAt ℝ φ (x, t))
    (he : deriv (fun u ↦ w (x, u)) t + fderiv ℝ (fun y ↦ w (y, t)) x (w (x, t)) =
      -(ρ⁻¹ • gradient (fun y ↦ p (y, t)) x) - gradient (fun y ↦ φ (y, t)) x) (d : Space) :
    ρ * inner ℝ (fderiv ℝ w (x, t) (w (x, t), 1)) d =
      -(fderiv ℝ p (x, t) (d, 0) + ρ * fderiv ℝ φ (x, t) (d, 0)) := by
  have time : deriv (fun u ↦ w (x, u)) t = fderiv ℝ w (x, t) (0, 1) :=
    (hw.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt.deriv
  rw [time, spatialPartial hw, ← map_add] at he
  simp only [Prod.mk_add_mk, zero_add, add_zero] at he
  rw [he, inner_sub_left, inner_neg_left, real_inner_smul_left, inner_gradient_left,
    inner_gradient_left, spatialPartial hp, spatialPartial hφ]
  field_simp [hρ.ne']
  ring

-- Euler's momentum equation alone gives constant circulation. The public theorem below
-- retains incompressibility to match the source statement.
private lemma circulation_of_momentum
    {U : Set Space} (hU : IsOpen U)
    {J : Set ℝ} (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    {ρ : ℝ} (hρ : 0 < ρ)
    {v : Space → ℝ → Space}
    {p Φ : Space → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (fun z : Space × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : Space × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : Space × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {γ : ℝ → Space}
    (hγContinuous : ContinuousOn γ (Icc 0 1))
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U)
    (hγClosed : γ 0 = γ 1)
    (hγC1 : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
        ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    {I : Set ℝ} (hIInterval : I.OrdConnected) (hIJ : I ⊆ J) (ht₀I : t₀ ∈ I)
    {X : ℝ → Space → Space}
    (hXInitial : ∀ a ∈ U, X t₀ a = a)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1,
      IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) I)
    (hXU : ∀ t ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, X t (γ s) ∈ U) :
    let C : ℝ → ℝ → Space := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    ∀ t ∈ I, Γ t = Γ t₀ := by
  intro C Γ T hT
  let w : Space × ℝ → Space := fun z ↦ v z.1 z.2
  let P : Space × ℝ → ℝ := fun z ↦ ρ⁻¹ * p z.1 z.2 + Φ z.1 z.2
  let H (u s : ℝ) := inner ℝ (w (C u s, u)) (w (C u s, u)) / 2 - P (C u s, u)
  let A (s : ℝ) := ∫ u in t₀..T, H u s
  have hO := hU.prod hJ
  have hP : ContDiffOn ℝ 1 P (U ×ˢ J) := (contDiffOn_const.mul hp).add hΦ
  have he (z : Space × ℝ) (hz : z ∈ U ×ˢ J) (d : Space) :
      inner ℝ (fderiv ℝ w z (w z, 1)) d = -fderiv ℝ P z (d, 0) := by
    let p' : Space × ℝ → ℝ := fun z ↦ p z.1 z.2
    let φ : Space × ℝ → ℝ := fun z ↦ Φ z.1 z.2
    have hd : DifferentiableAt ℝ p' z :=
      (hp.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have hφ : DifferentiableAt ℝ φ z :=
      (hΦ.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have h := spacetimeMomentum (w := w) hρ
      ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero) hd hφ
      (hEuler _ hz.1 _ hz.2) d
    have hsum : fderiv ℝ P z = ρ⁻¹ • fderiv ℝ p' z + fderiv ℝ φ z :=
      ((hd.hasFDerivAt.const_mul ρ⁻¹).add hφ.hasFDerivAt).fderiv
    rw [hsum]
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hρ.ne']
    linarith only [h]
  obtain ⟨n, a, ha, ha₀, ha₁, hγ⟩ := hγC1
  have hsub := hIInterval.uIcc_subset ht₀I hT
  have hm {u s} (hu : u ∈ uIcc t₀ T) (hs : s ∈ Icc (0 : ℝ) 1) : (C u s, u) ∈ U ×ˢ J :=
    ⟨hXU _ (hsub hu) _ hs, hJInterval.uIcc_subset ht₀ (hIJ hT) hu⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ (C q.1 q.2, q.1)) (uIcc t₀ T ×ˢ Icc 0 1) :=
    pathFamilyContinuous hO (hv.prodMk (contDiffOn_const (c := (1 : ℝ))))
      (hγContinuous.prodMk (continuousOn_const (c := t₀)))
      (fun s hs ↦ Prod.ext (hXInitial _ (hγU s hs)) rfl)
      (fun s hs u hu ↦ ((hX s hs).mono hsub u hu).prodMk (hasDerivWithinAt_id _ _))
      (fun _ hq ↦ hm hq.1 hq.2)
  have hsum := joinArcs (A := A) a (fun i ↦ by
    have hab := ha i.castSucc_lt_succ
    have hab' : Icc (a i.castSucc) (a i.succ) ⊆ Icc 0 1 := by
      rw [← ha₀, ← ha₁]
      exact Icc_subset_Icc (ha.monotone (Fin.zero_le _)) (ha.monotone (Fin.le_last _))
    exact arcBalance (C := C) hO hv hP he hab hab' (hγ i)
      (fun s hs ↦ hXInitial _ (hγU _ (hab' hs)))
      (fun s hs ↦ (hX s (hab' hs)).mono hsub)
      (fun _ hu _ hs ↦ hm hu (hab' hs)) (hc.mono (prod_mono Subset.rfl hab')))
  have hclosed : A 1 = A 0 := by simp [A, H, C, hγClosed]
  exact sub_eq_zero.mp (by simpa [ha₀, ha₁, hclosed, Γ, w] using hsum.2.2)

/-- In an inviscid incompressible fluid on an open set `U ⊆ ℝ³` and an open time interval `J`,
let the velocity `v`, pressure `p`, and body-force potential `Φ` be jointly `C¹`, with constant
density `ρ > 0`, satisfying Euler's momentum equation and zero spatial divergence. If `X` follows
the fluid, starts at the identity at `t₀ ∈ J`, and transports a continuous closed piecewise `C¹`
curve `γ` inside `U` throughout an interval `I ⊆ J` containing `t₀`, then the circulation
`Γ t = ∫ s in 0..1, ⟪v (X t (γ s)) t, ∂ₛ(X t (γ s))⟫` is constant on `I`.

Piecewise `C¹` means `C¹` on each closed subinterval of a finite strictly increasing partition
of `[0, 1]`; tangents need not match at the joins. The parameter derivative is taken within
`[0, 1]`. Its values at the finitely many corners do not affect the integral. Particle paths are
required on `I` only for labels on the initial curve; derivatives within `I` allow endpoints and
singleton intervals. Spatial divergence is the sum of the diagonal entries of the spatial
Fréchet derivative in the standard orthonormal basis of `ℝ³`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 2.2.2,
"Kelvin's Circulation Theorem", p. 29, with Euler equation (2.6) of Section 2.1; published as
*Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press. -/
public theorem kelvin_circulation_constant
    (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (J : Set ℝ) (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    (ρ : ℝ) (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hv : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2) (U ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => Φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x)
    (_hIncompressible : ∀ x ∈ U, ∀ t ∈ J,
      (∑ i : Fin 3, (fderiv ℝ (fun y => v y t) x (EuclideanSpace.single i 1)) i) = 0)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγContinuous : ContinuousOn γ (Icc 0 1))
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U)
    (hγClosed : γ 0 = γ 1)
    (hγC1 : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
        ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)))
    (I : Set ℝ) (hIInterval : I.OrdConnected) (hIJ : I ⊆ J) (ht₀I : t₀ ∈ I)
    (X : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hXInitial : ∀ a ∈ U, X t₀ a = a)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1,
      IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) I)
    (hXU : ∀ t ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, X t (γ s) ∈ U) :
    let C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    ∀ t ∈ I, Γ t = Γ t₀ :=
  circulation_of_momentum hU hJ hJInterval hρ hv hp hΦ hEuler ht₀ hγContinuous hγU hγClosed hγC1
    hIInterval hIJ ht₀I hXInitial hX hXU

end WantedExt.Physics
