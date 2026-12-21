/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.ScalarConservationLaw
import MathlibExt.Analysis.InnerProductSpace.LineIsometry
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Rankine–Hugoniot condition

Translation by the shock position turns each side into a rectangle. Integrating the two
components of the space-time flux on these rectangles leaves the difference of their normal
traces at the common edge.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.InnerProductSpace.LineIsometry
open MathlibExt.Analysis.ScalarConservationLawWanted

noncomputable section

namespace MathlibExt.Analysis.RankineHugoniotWanted

private theorem lineIsometry_single (x : ℝ) : lineIsometry x = EuclideanSpace.single 0 x := by
  ext i
  fin_cases i
  simp

private def chart : (ℝ × ℝ) ≃L[ℝ] E 2 :=
  (show (ℝ × ℝ) ≃ₗ[ℝ] E 2 from
    { toFun := fun p => WithLp.toLp 2 ![p.2, p.1]
      invFun := fun z => (z 1, z 0)
      left_inv := fun _ => rfl
      right_inv := by intro p; ext i; fin_cases i <;> rfl
      map_add' := by intro p q; ext i; fin_cases i <;> rfl
      map_smul' := by intro c p; ext i; fin_cases i <;> rfl }).toContinuousLinearEquiv

private theorem chart_apply (p : ℝ × ℝ) : chart p = spacetimePoint (lineIsometry p.1) p.2 := by
  ext i
  fin_cases i
  · rfl
  · exact (lineIsometry_apply p.1 0).symm

private theorem chart_x : chart (1, 0) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> rfl

private theorem chart_t : chart (0, 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> rfl

private abbrev rect (a b T : ℝ) := Icc a b ×ˢ Icc 0 T

-- Use within-derivatives on each closed rectangle, including its corners.
private def dir (s : Set (ℝ × ℝ)) (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderivWithin ℝ g s p v

private theorem cont_dir {a b T : ℝ} (hab : a < b) (hT : 0 < T) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (rect a b T)) (v : ℝ × ℝ) :
    ContinuousOn (dir (rect a b T) v g) (rect a b T) :=
  (hg.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT))
    (by norm_num)).clm_apply continuousOn_const

private theorem deriv_slice_t {a b T x t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (rect a b T)) (hx : x ∈ Icc a b) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => g (x, s)) (dir (rect a b T) (0, 1) g (x, t)) (Icc 0 T) t := by
  have h := (hg.differentiableOn (by norm_num) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  exact h.comp_hasDerivWithinAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt (fun _ hs => ⟨hx, hs⟩)

private theorem deriv_slice_x {a b T x t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (rect a b T)) (hx : x ∈ Icc a b) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => g (y, t)) (dir (rect a b T) (1, 0) g (x, t)) (Icc a b) x := by
  have h := (hg.differentiableOn (by norm_num) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hm : MapsTo (fun y : ℝ => (y, t)) (Icc a b) (rect a b T) := fun _ hy => ⟨hy, ht⟩
  exact h.comp_hasDerivWithinAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt hm

private def ix (a b : ℝ) (g : ℝ × ℝ → ℝ) (t : ℝ) := ∫ y in a..b, g (y, t)

private theorem cont_ix {a b T : ℝ} (hab : a ≤ b) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (rect a b T)) : ContinuousOn (ix a b g) (Icc 0 T) :=
  intervalIntegral.continuousOn_integral_on_rectangle hab (f := fun x t => g (x, t)) hg

private theorem rectangle_time {a b T : ℝ} (hab : a < b) (hT : 0 < T) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (rect a b T)) :
    (∫ t in 0..T, ix a b (dir (rect a b T) (0, 1) g) t) = ix a b g T - ix a b g 0 := by
  have hd := cont_dir hab hT hg (0, 1)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (cont_ix hab.le hg.continuousOn) _
    ((cont_ix hab.le hd).intervalIntegrable_of_Icc hT.le)
  intro t ht
  exact (intervalIntegral.hasDerivWithinAt_integral_on_rectangle hab.le
    (f := fun x t => g (x, t)) (p := fun x t => dir (rect a b T) (0, 1) g (x, t))
    hg.continuousOn hd (fun _ hx _ ht => deriv_slice_t hg hx ht) ⟨ht.1.le, ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private theorem rectangle_space {a b T t : ℝ} (hab : a < b) (hT : 0 < T) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (rect a b T)) (ht : t ∈ Icc 0 T) :
    ix a b (dir (rect a b T) (1, 0) g) t = g (b, t) - g (a, t) := by
  have slice {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (rect a b T)) :
      ContinuousOn (fun x => w (x, t)) (Icc a b) := hw.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (slice hg.continuousOn)
    (fun x hx => (deriv_slice_x hg ⟨hx.1.le, hx.2.le⟩ ht).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    ((slice (cont_dir hab hT hg (1, 0))).intervalIntegrable_of_Icc hab.le)

private abbrev plane := ℝ × ℝ
private abbrev ex : plane := (1, 0)
private abbrev et : plane := (0, 1)
private def diff (v : plane) (g : plane → ℝ) (p : plane) := fderiv ℝ g p v
private def state (u : E 1 → ℝ → ℝ) (p : plane) := u (lineIsometry p.1) p.2
private def flux (W : plane → ℝ) (f : ℝ → ℝ) (k : plane → ℝ) (p : plane) :=
  W p * diff et k p + f (W p) * diff ex k p
private def residual (W : plane → ℝ) (f : ℝ → ℝ) (p : plane) :=
  diff et W p + diff ex (f ∘ W) p
private def action (T : ℝ) (W : plane → ℝ) (f : ℝ → ℝ) (k : plane → ℝ) :=
  (∫ t in Ioo 0 T, ∫ x, flux W f k (x, t)) + ∫ x, W (x, 0) * k (x, 0)
private def tests (T : ℝ) (k : plane → ℝ) :=
  ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ ∀ p ∈ tsupport k, p.2 < T

private theorem test_comp {T : ℝ} {φ : E 2 → ℝ} (hφ : IsTestFunctionOn (spacetimeTestDomain T) φ) :
    tests T (φ ∘ chart) := by
  refine ⟨hφ.1.comp chart.contDiff,
    hφ.2.1.comp_isClosedEmbedding chart.toHomeomorph.isClosedEmbedding,
    fun p hp => ?_⟩
  change p ∈ tsupport (φ ∘ chart.toHomeomorph) at hp
  rw [tsupport_comp_eq_preimage φ chart.toHomeomorph] at hp
  exact hφ.2.2 hp

private theorem test_back {T : ℝ} {k : plane → ℝ} (hk : tests T k) :
    IsTestFunctionOn (spacetimeTestDomain T) (k ∘ chart.symm) := by
  refine ⟨hk.1.comp chart.symm.contDiff,
    hk.2.1.comp_isClosedEmbedding chart.symm.toHomeomorph.isClosedEmbedding, fun p hp => ?_⟩
  change p ∈ tsupport (k ∘ chart.symm.toHomeomorph) at hp
  rw [tsupport_comp_eq_preimage k chart.symm.toHomeomorph] at hp
  exact hk.2.2 (chart.symm p) hp

private theorem action_chart (T : ℝ) (u : E 1 → ℝ → ℝ) (f : ℝ → ℝ)
    {φ : E 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    action T (state u) f (φ ∘ chart) =
      (∫ t in Ioo 0 T, ∫ x, u x t * partialDeriv 0 φ (spacetimePoint x t) +
        ∑ i : Fin 1, EuclideanSpace.single 0 (f (u x t)) i *
          partialDeriv i.succ φ (spacetimePoint x t)) + ∫ x, u x 0 * φ (spacetimePoint x 0) := by
  have coord (g : E 1 → ℝ) : (∫ x, g (lineIsometry x)) = ∫ x, g x :=
    lineIsometry.measurePreserving.integral_comp lineIsometry.toHomeomorph.measurableEmbedding g
  unfold action
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    rw [← coord]
    apply integral_congr_ae
    filter_upwards [] with x
    have hd := (hφ.differentiable (by norm_num) (chart (x, t))).hasFDerivAt.comp (x, t)
      chart.hasFDerivAt
    have he : chart.toContinuousLinearMap et = EuclideanSpace.single 0 1 := chart_t
    have hx : chart.toContinuousLinearMap ex = EuclideanSpace.single 1 1 := chart_x
    simp [flux, diff, hd.fderiv, state, partialDeriv, he, hx, chart_apply]
  · rw [← coord]
    simp only [Function.comp_apply, chart_apply, state]

private def away (T : ℝ) (γ : ℝ → ℝ) : Set plane := {p | p.2 ∈ Ioo 0 T ∧ p.1 ≠ γ p.2}

private theorem time_cont {T : ℝ} {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {p : plane} (ht : p.2 ∈ Ioo 0 T) : ContinuousAt (fun q : plane => γ q.2) p :=
  ((hγ.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)).comp continuous_snd.continuousAt)

private theorem open_away {T : ℝ} {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) :
    IsOpen (away T γ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change (Prod.snd ⁻¹' Ioo 0 T ∩ {q : plane | q.1 ≠ γ q.2}) ∈ 𝓝 p
  apply inter_mem ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp.1)
  rcases lt_or_gt_of_ne hp.2 with h | h
  · exact (continuous_fst.continuousAt.eventually_lt (time_cont hγ hp.1) h).mono fun _ => ne_of_lt
  · exact ((time_cont hγ hp.1).eventually_lt continuous_fst.continuousAt h).mono fun _ => ne_of_gt

private theorem state_reg {T : ℝ} {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u m v : E 1 → ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 (Function.uncurry m) {p | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) {p | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hem : ∀ x t, t ∈ Ico 0 T → x 0 < γ t → u x t = m x t)
    (hev : ∀ x t, t ∈ Ico 0 T → γ t < x 0 → u x t = v x t) :
    ContDiffOn ℝ 1 (state u) (away T γ) := by
  have lift : ContDiff ℝ 1 (fun p : plane => (lineIsometry p.1, p.2)) :=
    (lineIsometry.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd
  intro p hp
  have htime := (isOpen_Ioo.preimage
    (continuous_snd : Continuous (Prod.snd : plane → ℝ))).mem_nhds hp.1
  rcases lt_or_gt_of_ne hp.2 with h | h
  · let S : Set plane := {q | q.2 ∈ Ioo 0 T ∧ q.1 < γ q.2}
    have hS : S ∈ 𝓝 p := inter_mem htime
      (continuous_fst.continuousAt.eventually_lt (time_cont hγ hp.1) h)
    have hreg : ContDiffOn ℝ 1 (state m) S := hm.comp lift.contDiffOn (fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, by simpa only [lineIsometry_apply] using hq.2.le⟩)
    apply ((hreg.contDiffAt hS).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hS] with q hq
    exact hem _ _ (Ioo_subset_Ico_self hq.1) (by simpa only [lineIsometry_apply] using hq.2)
  · let S : Set plane := {q | q.2 ∈ Ioo 0 T ∧ γ q.2 < q.1}
    have hS : S ∈ 𝓝 p := inter_mem htime
      ((time_cont hγ hp.1).eventually_lt continuous_fst.continuousAt h)
    have hreg : ContDiffOn ℝ 1 (state v) S := hv.comp lift.contDiffOn (fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, by simpa only [lineIsometry_apply] using hq.2.le⟩)
    apply ((hreg.contDiffAt hS).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hS] with q hq
    exact hev _ _ (Ioo_subset_Ico_self hq.1) (by simpa only [lineIsometry_apply] using hq.2)

private theorem residual_eq {u : E 1 → ℝ → ℝ} {f : ℝ → ℝ} {p : plane}
    (h : DifferentiableAt ℝ (state u) p) (hf : DifferentiableAt ℝ f (state u p)) :
    residual (state u) f p = deriv (fun s => u (lineIsometry p.1) s) p.2 +
      partialDeriv 0 (fun y => f (u y p.2)) (lineIsometry p.1) := by
  have ht := h.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hh : HasFDerivAt (fun y : E 1 => (lineIsometry.symm y, p.2)) _ (lineIsometry p.1) :=
    lineIsometry.symm.toContinuousLinearEquiv.hasFDerivAt.prodMk
      (hasFDerivAt_const p.2 (lineIsometry p.1))
  have hd : HasFDerivAt (f ∘ state u) (fderiv ℝ (f ∘ state u) p)
      (lineIsometry.symm (lineIsometry p.1), p.2) := by
    simpa only [lineIsometry.symm_apply_apply] using (hf.comp p h).hasFDerivAt
  have hx := hd.comp (lineIsometry p.1) hh
  have hx' : HasFDerivAt (fun y : E 1 => f (u y p.2))
      ((fderiv ℝ (f ∘ state u) p) ∘L
        (lineIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.prod 0))
      (lineIsometry p.1) := by
    simpa only [Function.comp_def, state, lineIsometry.apply_symm_apply] using hx
  unfold residual diff partialDeriv
  rw [← ht.deriv, hx'.fderiv]
  congr 1

private theorem localized_integrable {D : Set plane} (hD : IsOpen D) {g k : plane → ℝ}
    (hg : ContinuousOn g D) (hk : Continuous k) (hc : HasCompactSupport k) (hs : tsupport k ⊆ D) :
    Integrable (fun p => g p * k p) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_left
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ tsupport k
  · exact (hg.continuousAt (hD.mem_nhds (hs hp))).mul hk.continuousAt
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    simp [hq]

private theorem ibp_local {D : Set plane} (hD : IsOpen D) {g k : plane → ℝ} (v : plane)
    (hg : ContDiffOn ℝ 1 g D) (hk : ContDiff ℝ 1 k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ D) :
    (∫ p, diff v g p * k p) + (∫ p, g p * diff v k p) = 0 := by
  have hgc : ContinuousOn (diff v g) D :=
    (hg.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  have hkc : Continuous (diff v k) :=
    (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let _ : (volume : Measure plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have h : (∫ p, g p * diff v k p) = -(∫ p, diff v g p * k p) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
      (localized_integrable hD hgc hk.continuous hc hs)
      (localized_integrable hD hg.continuousOn hkc (hc.fderiv_apply ℝ v)
        (fun _ hp => hs (tsupport_fderiv_apply_subset ℝ v hp)))
      (localized_integrable hD hg.continuousOn hk.continuous hc hs)
      (fun _ hp => (hg.contDiffAt (hD.mem_nhds (hs hp))).differentiableAt one_ne_zero)
      (fun p _ => hk.differentiable one_ne_zero p)
  rw [h, add_neg_cancel]

private theorem fundamental {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)] [Measure.IsOpenPosMeasure (volume : Measure X)]
    {D : Set X} (hD : IsOpen D) {g : X → ℝ} (hg : ContinuousOn g D)
    (h : ∀ k : X → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ D →
      (∫ x, k x • g x) = 0) : ∀ p ∈ D, g p = 0 := by
  have hae := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn hD.measurableSet) h
  exact fun _ hp => Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hD.measurableSet).mpr hae)
    hD hg (continuousOn_const (c := (0 : ℝ))) hp

-- Compactly supported tests off the shock recover the classical equation there.
private theorem bulk_of_weak {T : ℝ} {γ f : ℝ → ℝ} {W : plane → ℝ}
    (hD : IsOpen (away T γ)) (hg : ContDiffOn ℝ 1 W (away T γ)) (hf : ContDiff ℝ 1 f)
    (hw : ∀ k, tests T k → action T W f k = 0) : ∀ p ∈ away T γ, residual W f p = 0 := by
  let D := away T γ
  have hF : ContDiffOn ℝ 1 (f ∘ W) D := hf.comp_contDiffOn hg
  have hder {g : plane → ℝ} (h : ContDiffOn ℝ 1 g D) (v : plane) : ContinuousOn (diff v g) D :=
    (h.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const
  apply fundamental hD ((hder hg et).add (hder hF ex))
  intro k hk hc hs
  have hk₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hdk (v : plane) : Continuous (diff v k) :=
    (hk₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi {g : plane → ℝ} (h : ContDiffOn ℝ 1 g D) (v : plane) :=
    localized_integrable hD h.continuousOn (hdk v) (hc.fderiv_apply ℝ v)
      (fun _ hp => hs (tsupport_fderiv_apply_subset ℝ v hp))
  have hwi : Integrable (flux W f k) ((volume : Measure ℝ).prod volume) := (hi hg et).add (hi hF ex)
  have hweak := hw k ⟨hk, hc, fun p hp => (hs hp).1.2⟩
  have hzero (x t : ℝ) (ht : t ∉ Ioo 0 T) : (x, t) ∉ tsupport k := fun h => ht (hs h).1
  have hinit : (∫ x, W (x, 0) * k (x, 0)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with x
    simp [image_eq_zero_of_notMem_tsupport (hzero x 0 (by simp))]
  have htime : (∫ p, flux W f k p) = 0 := by
    rw [show volume = (volume : Measure ℝ).prod volume from rfl, integral_prod_symm _ hwi,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)]
    · simpa [action, hinit] using hweak
    · intro t ht
      apply integral_eq_zero_of_ae
      filter_upwards [] with x
      simp [flux, diff, fderiv_of_notMem_tsupport ℝ (hzero x t ht)]
  change (∫ p, W p * diff et k p + (f ∘ W) p * diff ex k p) = 0 at htime
  rw [integral_add (hi hg et) (hi hF ex)] at htime
  have hparts₁ := ibp_local hD et hg hk₁ hc hs
  have hparts₂ := ibp_local hD ex hF hk₁ hc hs
  calc
    _ = ∫ p, diff et W p * k p + diff ex (f ∘ W) p * k p := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [smul_eq_mul, Pi.add_apply]
      ring
    _ = _ := by
      rw [integral_add (localized_integrable hD (hder hg et) hk.continuous hc hs)
        (localized_integrable hD (hder hF ex) hk.continuous hc hs)]
      change (∫ p, W p * diff et k p) + (∫ p, (f ∘ W) p * diff ex k p) = 0 at htime
      linarith

private def shift (γ : ℝ → ℝ) (p : plane) : plane := (p.1 + γ p.2, p.2)
private def speed (T : ℝ) (γ : ℝ → ℝ) := derivWithin γ (Icc 0 T)

private theorem shift_diff {γ : ℝ → ℝ} {T : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    (a b : ℝ) : ContDiffOn ℝ 1 (shift γ) (rect a b T) :=
  (contDiff_fst.contDiffOn.add (hγ.comp contDiff_snd.contDiffOn
    (fun p (hp : p ∈ rect a b T) => hp.2))).prodMk
    contDiff_snd.contDiffOn

-- The extra transport term of a translated time derivative cancels a spatial derivative.
private theorem translated_div {γ : ℝ → ℝ} {T a b : ℝ} {q r Q F : plane → ℝ} {p : plane}
    (hp : p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo 0 T) (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    (hQ : DifferentiableAt ℝ Q (shift γ p)) (hF : DifferentiableAt ℝ F (shift γ p))
    (hq : q =ᶠ[𝓝 p] Q ∘ shift γ) (hr : r =ᶠ[𝓝 p] F ∘ shift γ) :
    dir (rect a b T) et q p + dir (rect a b T) ex r p -
      speed T γ p.2 * dir (rect a b T) ex q p = (diff et Q + diff ex F) (shift γ p) := by
  have hn : rect a b T ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
    (Icc_mem_nhds hp.2.1 hp.2.2)
  have hd := ((hγ.contDiffAt (Icc_mem_nhds hp.2.1 hp.2.2)).differentiableAt one_ne_zero).hasDerivAt
  have hl := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add
    (hd.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hq' := (hQ.hasFDerivAt.comp p hl).congr_of_eventuallyEq hq
  have hr' := (hF.hasFDerivAt.comp p hl).congr_of_eventuallyEq hr
  unfold dir speed diff
  rw [fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds hn, hq'.fderiv, hr'.fderiv,
    derivWithin_of_mem_nhds (Icc_mem_nhds hp.2.1 hp.2.2)]
  change (fderiv ℝ Q _) (0 + (1 : ℝ) • deriv γ p.2, 1) +
      (fderiv ℝ F _) (1 + (0 : ℝ) • deriv γ p.2, 0) -
      deriv γ p.2 * (fderiv ℝ Q _) (1 + (0 : ℝ) • deriv γ p.2, 0) = _
  simp only [one_smul, zero_smul, zero_add, add_zero, Pi.add_apply]
  rw [show (deriv γ p.2, (1 : ℝ)) = deriv γ p.2 • (1, 0) + ((0, 1) : plane) by ext <;> simp,
    map_add, map_smul]
  simp only [smul_eq_mul]; ring

private theorem flux_eq_div {W k : plane → ℝ} {f : ℝ → ℝ} {p : plane}
    (hW : DifferentiableAt ℝ W p) (hf : ContDiff ℝ 1 f) (hk : DifferentiableAt ℝ k p)
    (hzero : residual W f p = 0) :
    flux W f k p = (diff et (fun z => W z * k z) + diff ex (fun z => f (W z) * k z)) p := by
  have hF := (hf.differentiable one_ne_zero (W p)).comp p hW
  unfold flux residual diff at *
  rw [Pi.add_apply, fderiv_fun_mul hW hk]
  have hF' : DifferentiableAt ℝ (fun z => f (W z)) p := hF
  rw [fderiv_fun_mul hF' hk]
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [Function.comp_def] at hzero
  linear_combination -(k p) * hzero

private def stripDiv (a b T : ℝ) (γ : ℝ → ℝ) (q r : plane → ℝ) (p : plane) :=
  dir (rect a b T) et q p + dir (rect a b T) ex r p - speed T γ p.2 * dir (rect a b T) ex q p

private def edge (T : ℝ) (γ : ℝ → ℝ) (q r : plane → ℝ) (x t : ℝ) :=
  r (x, t) - speed T γ t * q (x, t)

private theorem speed_cont {T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) :
    ContinuousOn (speed T γ) (Icc 0 T) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hγ |>.2

private theorem strip_cont {a b T : ℝ} (hab : a < b) (hT : 0 < T) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) {q r : plane → ℝ}
    (hq : ContDiffOn ℝ 1 q (rect a b T)) (hr : ContDiffOn ℝ 1 r (rect a b T)) :
    ContinuousOn (stripDiv a b T γ q r) (rect a b T) :=
  ((cont_dir hab hT hq et).add (cont_dir hab hT hr ex)).sub
    (((speed_cont hT hγ).comp continuous_snd.continuousOn fun p (hp : p ∈ rect a b T) => hp.2).mul
      (cont_dir hab hT hq ex))

private theorem edge_cont {a b T x : ℝ} (hT : 0 < T) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) {q r : plane → ℝ}
    (hq : ContinuousOn q (rect a b T)) (hr : ContinuousOn r (rect a b T)) (hx : x ∈ Icc a b) :
    ContinuousOn (edge T γ q r x) (Icc 0 T) := by
  have sl {g : plane → ℝ} (h : ContinuousOn g (rect a b T)) :
      ContinuousOn (fun t => g (x, t)) (Icc 0 T) :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)
  exact (sl hr).sub ((speed_cont hT hγ).mul (sl hq))

private theorem strip_integral {a b T : ℝ} (hab : a < b) (hT : 0 < T) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) {q r : plane → ℝ}
    (hq : ContDiffOn ℝ 1 q (rect a b T)) (hr : ContDiffOn ℝ 1 r (rect a b T)) :
    (∫ t in 0..T, ix a b (stripDiv a b T γ q r) t) = ix a b q T - ix a b q 0 +
      ∫ t in 0..T, edge T γ q r b t - edge T γ q r a t := by
  have he (x) (hx : x ∈ Icc a b) := edge_cont hT hγ hq.continuousOn hr.continuousOn hx
  have hd := cont_dir hab hT hq et
  have i₁ : IntervalIntegrable (ix a b (dir (rect a b T) et q)) volume 0 T :=
    (cont_ix hab.le hd).intervalIntegrable_of_Icc hT.le
  have i₂ : IntervalIntegrable (fun t => edge T γ q r b t - edge T γ q r a t) volume 0 T :=
    ((he b ⟨hab.le, le_rfl⟩).sub (he a ⟨le_rfl, hab.le⟩)).intervalIntegrable_of_Icc hT.le
  rw [← rectangle_time hab hT hq]
  change _ = (∫ t in 0..T, ix a b (dir (rect a b T) et q) t) + _
  rw [← intervalIntegral.integral_add i₁ i₂]
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hi {g : plane → ℝ} (h : ContinuousOn g (rect a b T)) :
      IntervalIntegrable (fun y => g (y, t)) volume a b :=
    (h.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, ht'⟩))
      |>.intervalIntegrable_of_Icc hab.le
  have hiq := hi (cont_dir hab hT hq ex)
  have hir := hi (cont_dir hab hT hr ex)
  change (∫ y in a..b, _ + _ - speed T γ t * _) = _
  rw [intervalIntegral.integral_sub ((hi hd).add hir) (hiq.const_mul _),
    intervalIntegral.integral_add (hi hd) hir, intervalIntegral.integral_const_mul]
  change ix a b _ t + ix a b _ t - _ * ix a b _ t = _
  rw [rectangle_space hab hT hr ht', rectangle_space hab hT hq ht']
  unfold edge; ring

private theorem split_at_zero {R c : ℝ} (hR : 0 < R) (g gL gP : ℝ → ℝ)
    (hL : ContinuousOn gL (Icc (-R) 0)) (hP : ContinuousOn gP (Icc 0 R))
    (eL : ∀ y ∈ Ioo (-R) 0, g (y + c) = gL y) (eP : ∀ y ∈ Ioo 0 R, g (y + c) = gP y)
    (hz : ∀ y, R ≤ |y| → g (y + c) = 0) :
    (∫ x, g x) = (∫ y in (-R)..0, gL y) + ∫ y in 0..R, gP y := by
  have ha := neg_nonpos.mpr hR.le
  have hi {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hc : ContinuousOn h (Icc a b))
      (he : EqOn (fun y => g (y + c)) h (Ioo a b)) :
      IntervalIntegrable (fun y => g (y + c)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab,
      integrableOn_congr_fun he measurableSet_Ioo]
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← intervalIntegral.integral_congr_Ioo_of_le ha eL,
    ← intervalIntegral.integral_congr_Ioo_of_le hR.le eP,
    intervalIntegral.integral_add_adjacent_intervals (hi ha hL eL) (hi hR.le hP eP),
    intervalIntegral.integral_of_le (ha.trans hR.le), ← integral_add_right_eq_self g c]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply hz
  by_contra! h
  exact hy ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

private def jump (T : ℝ) (γ f : ℝ → ℝ) (m v : plane → ℝ) (t : ℝ) :=
  speed T γ t * (v (0, t) - m (0, t)) - (f (v (0, t)) - f (m (0, t)))

-- For a classical solution on each strict side, only the interface flux survives.
private theorem shock_balance {T : ℝ} (hT : 0 < T) {γ f : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) (hf : ContDiff ℝ 1 f) {W m v k : plane → ℝ}
    (hk : tests T k) (hW : ContDiffOn ℝ 1 W (away T γ))
    (hpde : ∀ p ∈ away T γ, residual W f p = 0)
    (hm : ∀ R > 0, ContDiffOn ℝ 1 m (rect (-R) 0 T))
    (hv : ∀ R > 0, ContDiffOn ℝ 1 v (rect 0 R T))
    (em : ∀ y t, t ∈ Ico 0 T → y < 0 → m (y, t) = W (shift γ (y, t)))
    (ev : ∀ y t, t ∈ Ico 0 T → 0 < y → v (y, t) = W (shift γ (y, t))) :
    action T W f k = ∫ t in 0..T, jump T γ f m v t * k (γ t, t) := by
  obtain ⟨K, hK⟩ := hk.2.1.bddAbove_image (continuous_abs.comp continuous_fst).continuousOn
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hγ.continuousOn)
  let R := |K| + |L| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have far {y t : ℝ} (ht : t ∈ Icc 0 T) (hy : R ≤ |y|) : shift γ (y,t) ∉ tsupport k := by
    intro hs
    have hx : |y + γ t| ≤ K := hK ⟨_, hs, rfl⟩
    have ht' : |γ t| ≤ L := hL ⟨_, ht, rfl⟩
    have ha := abs_sub (y + γ t) (γ t)
    rw [add_sub_cancel_right] at ha
    dsimp [R] at hy
    linarith [le_abs_self K, le_abs_self L]
  let ψ := k ∘ shift γ
  let q (w : plane → ℝ) (p : plane) := w p * ψ p
  let r (w : plane → ℝ) (p : plane) := f (w p) * ψ p
  let A (a b : ℝ) (w : plane → ℝ) := stripDiv a b T γ (q w) (r w)
  have reg {a b : ℝ} {w : plane → ℝ} (hw : ContDiffOn ℝ 1 w (rect a b T)) :
      ContDiffOn ℝ 1 (q w) (rect a b T) ∧ ContDiffOn ℝ 1 (r w) (rect a b T) := by
    have hk₁ : ContDiff ℝ 1 k := hk.1.of_le (by norm_num)
    have hψ := hk₁.comp_contDiffOn (shift_diff hγ a b)
    exact ⟨hw.mul hψ, (hf.comp_contDiffOn hw).mul hψ⟩
  have negR : -R < 0 := neg_lt_zero.mpr hR
  have hqm := (reg (hm R hR)).1
  have hrm := (reg (hm R hR)).2
  have hqv := (reg (hv R hR)).1
  have hrv := (reg (hv R hR)).2
  have hAm := strip_cont negR hT hγ hqm hrm
  have hAv := strip_cont hR hT hγ hqv hrv
  -- On the open rectangles the representative and the original solution agree as germs.
  have model {a b : ℝ} {w : plane → ℝ}
      (ag : ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T, w (y, t) = W (shift γ (y, t)))
      (off : ∀ y ∈ Ioo a b, y ≠ 0) {y t : ℝ} (hy : y ∈ Ioo a b) (ht : t ∈ Ioo 0 T) :
      flux W f k (shift γ (y, t)) = A a b w (y, t) := by
    have ha : shift γ (y, t) ∈ away T γ := ⟨ht, by simpa [shift] using off y hy⟩
    have hd := (hW.contDiffAt ((open_away hγ).mem_nhds ha)).differentiableAt one_ne_zero
    have hkd := hk.1.differentiable (by norm_num) (shift γ (y, t))
    have nh := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (y,t) ∈ Ioo a b ×ˢ Ioo 0 T from ⟨hy, ht⟩)
    have e : w =ᶠ[𝓝 (y,t)] W ∘ shift γ := by
      filter_upwards [nh] with p hp
      exact ag _ hp.1 _ hp.2
    rw [flux_eq_div hd hf hkd (hpde _ ha)]
    exact (translated_div ⟨hy, ht⟩ hγ (hd.mul hkd)
      (((hf.differentiable one_ne_zero _).comp _ hd).mul hkd)
      (e.mul (EventuallyEq.rfl (f := ψ))) ((e.fun_comp f).mul (EventuallyEq.rfl (f := ψ)))).symm
  have sl {a b t : ℝ} {g : plane → ℝ} (hg : ContinuousOn g (rect a b T)) (ht : t ∈ Icc 0 T) :
      ContinuousOn (fun y => g (y, t)) (Icc a b) :=
    hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy => ⟨hy, ht⟩
  have hs (t : ℝ) (ht : t ∈ Ioo 0 T) : (∫ x, flux W f k (x,t)) =
      ix (-R) 0 (A (-R) 0 m) t + ix 0 R (A 0 R v) t := by
    apply split_at_zero (c := γ t) hR _ _ _ (sl hAm (Ioo_subset_Icc_self ht))
      (sl hAv (Ioo_subset_Icc_self ht))
    · exact fun _ hy => model (fun y hy t ht => em y t (Ioo_subset_Ico_self ht) hy.2)
        (fun _ h => h.2.ne) hy ht
    · exact fun _ hy => model (fun y hy t ht => ev y t (Ioo_subset_Ico_self ht) hy.1)
        (fun _ h => h.1.ne') hy ht
    · intro y hy
      change flux W f k (shift γ (y,t)) = 0
      simp [flux, diff, fderiv_of_notMem_tsupport ℝ (far (Ioo_subset_Icc_self ht) hy)]
  -- At time zero the same spatial split holds, without identifying either shock value.
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hi : (∫ x, W (x,0) * k (x,0)) = ix (-R) 0 (q m) 0 + ix 0 R (q v) 0 := by
    apply split_at_zero (c := γ 0) hR _ _ _ (sl hqm.continuousOn ht₀) (sl hqv.continuousOn ht₀)
    · intro y hy; rw [show q m (y,0) = m (y,0) * ψ (y,0) from rfl, em y 0 ⟨le_rfl,hT⟩ hy.2]; rfl
    · intro y hy; rw [show q v (y,0) = v (y,0) * ψ (y,0) from rfl, ev y 0 ⟨le_rfl,hT⟩ hy.1]; rfl
    · intro y hy
      have hz := image_eq_zero_of_notMem_tsupport (far ht₀ hy)
      change W _ * k (shift γ (y,0)) = 0
      rw [hz, mul_zero]
  have hend (a b : ℝ) (w : plane → ℝ) : ix a b (q w) T = 0 := by
    trans ∫ _ in a..b, (0 : ℝ)
    swap
    · simp
    apply intervalIntegral.integral_congr
    intro y _
    have hn : shift γ (y,T) ∉ tsupport k := fun h => (lt_irrefl T) (hk.2.2 _ h)
    simp [q, ψ, image_eq_zero_of_notMem_tsupport hn]
  let B (a b : ℝ) (w : plane → ℝ) (t : ℝ) := edge T γ (q w) (r w) b t - edge T γ (q w) (r w) a t
  have iB {a b : ℝ} (hab : a ≤ b) {w : plane → ℝ} (hw : ContDiffOn ℝ 1 w (rect a b T)) :
      IntervalIntegrable (B a b w) volume 0 T := by
    have he (x) (hx : x ∈ Icc a b) :=
      edge_cont hT hγ (reg hw).1.continuousOn (reg hw).2.continuousOn hx
    exact ((he (x := b) ⟨hab, le_rfl⟩).sub (he (x := a) ⟨le_rfl, hab⟩))
      |>.intervalIntegrable_of_Icc hT.le
  unfold action
  rw [hi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_congr_Ioo_of_le hT.le hs, intervalIntegral.integral_add
      ((cont_ix negR.le hAm).intervalIntegrable_of_Icc hT.le)
      ((cont_ix hR.le hAv).intervalIntegrable_of_Icc hT.le),
    show (∫ t in 0..T, ix (-R) 0 (A (-R) 0 m) t) = _ from strip_integral negR hT hγ hqm hrm,
    show (∫ t in 0..T, ix 0 R (A 0 R v) t) = _ from strip_integral hR hT hγ hqv hrv, hend, hend]
  change (0 - _ + (∫ t in 0..T, B (-R) 0 m t) + (0 - _ + (∫ t in 0..T, B 0 R v t))) + _ = _
  have h := intervalIntegral.integral_add (iB negR.le (hm R hR)) (iB hR.le (hv R hR))
  trans (∫ t in 0..T, B (-R) 0 m t + B 0 R v t)
  · rw [h]; ring
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  have hψm : ψ (-R,t) = 0 := image_eq_zero_of_notMem_tsupport (f := k)
    (far (y := -R) (Ioo_subset_Icc_self ht) (by simpa only [abs_neg] using le_abs_self R))
  have hψv : ψ (R,t) = 0 := image_eq_zero_of_notMem_tsupport (f := k)
    (far (Ioo_subset_Icc_self ht) (le_abs_self _))
  have hψ₀ : ψ (0,t) = k (γ t,t) := by simp [ψ, shift]
  simp only [B, edge, q, r, hψm, hψv, hψ₀, jump]; ring

private theorem jump_of_actions {T : ℝ} (hT : 0 < T) {γ J : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc 0 T)) (hJ : ContinuousOn J (Icc 0 T))
    (h : ∀ k, tests T k → (∫ t in 0..T, J t * k (γ t, t)) = 0) : ∀ t ∈ Ioo 0 T, J t = 0 := by
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image (hγ.prodMk continuousOn_id).norm
  let b : ContDiffBump (0 : plane) := ⟨|L| + 1, |L| + 2, by positivity, by linarith⟩
  have hb (t) (ht : t ∈ Icc 0 T) : b (γ t,t) = 1 := by
    apply b.one_of_mem_closedBall
    change dist (γ t,t) 0 ≤ |L| + 1
    rw [dist_zero_right]
    have ht' : ‖(γ t,t)‖ ≤ L := hL ⟨t, ht, rfl⟩
    linarith [le_abs_self L]
  apply fundamental isOpen_Ioo (hJ.mono Ioo_subset_Icc_self)
  intro η hη _ hs
  let k (p : plane) := b p * η p.2
  have hks : tsupport k ⊆ Prod.snd ⁻¹' tsupport η := by
    apply closure_minimal _ ((isClosed_tsupport η).preimage continuous_snd)
    intro p hp
    apply subset_tsupport
    intro he
    apply hp
    simp [k, he]
  have hk : tests T k := ⟨b.contDiff.mul (hη.comp contDiff_snd), b.hasCompactSupport.mul_right,
    fun p hp => (hs (hks hp)).2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t ht =>
    show η t • J t = 0 by rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), zero_smul]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  refine Eq.trans ?_ (h k hk)
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  simp [k, hb t (Ioo_subset_Icc_self ht), mul_comm]

/-- **Rankine–Hugoniot characterization across a smooth shock curve.** Let `f` be a scalar
`C¹` flux, `T > 0`, and `γ` be `C¹` on `[0, T]`. Identify the spatial coordinate of `E 1`
with its coordinate `0`, and the scalar flux with `s ↦ EuclideanSpace.single 0 (f s)`.
Suppose `u ∈ L^∞(ℝ × (0, T))` has separate representatives `uMinus` and `uPlus` that are
`C¹` on the closed sides `0 ≤ t ≤ T, x ≤ γ(t)` and `0 ≤ t ≤ T, x ≥ γ(t)`, respectively.
They agree with `u` on their strict sides for `0 ≤ t < T`, including at time zero;
thus the essentially bounded data `u₀(x) = u(x, 0)` are the initial trace away from the
single point `x = γ(0)`. No compatibility of the two representatives on the shock is assumed.
The one-sided shock traces are `u₋(t) = uMinus(γ(t), t)` and
`u₊(t) = uPlus(γ(t), t)`.

Then `u` is an integral weak solution with data `u₀` if and only if
`u_t + (f(u))_x = 0` at every point with `0 < t < T` and `x ≠ γ(t)`, and
`γ'(t) * (u₊(t) - u₋(t)) = f(u₊(t)) - f(u₋(t))` for every `0 < t < T`.
The multiplicative jump identity includes the case of equal traces.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 139–141, https://doi.org/10.1090/gsm/019;
P. D. Lax, *Hyperbolic systems of conservation laws II*,
Comm. Pure Appl. Math. 10 (1957), 537–566, Section 2, pp. 542–544,
https://doi.org/10.1002/cpa.3160100406. -/
public theorem integral_weak_solution_iff_rankine_hugoniot
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T))
    {u uMinus uPlus : E 1 → ℝ → ℝ}
    (hu : MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))))
    (hu₀ : MemLp (fun x => u x 0) ∞ volume)
    (hMinus : ContDiffOn ℝ 1 (Function.uncurry uMinus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ p.1 0 ≤ γ p.2})
    (hPlus : ContDiffOn ℝ 1 (Function.uncurry uPlus)
      {p : E 1 × ℝ | p.2 ∈ Icc 0 T ∧ γ p.2 ≤ p.1 0})
    (hMinus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → x 0 < γ t →
      u x t = uMinus x t)
    (hPlus_eq : ∀ (x : E 1) (t : ℝ), t ∈ Ico 0 T → γ t < x 0 →
      u x t = uPlus x t) :
    MathlibExt.Analysis.ScalarConservationLawWanted.IsIntegralWeakSolution T
        (fun s => EuclideanSpace.single 0 (f s)) (fun x => u x 0) u ↔
      (∀ (x : E 1) (t : ℝ), t ∈ Ioo 0 T → x 0 ≠ γ t →
        deriv (fun s => u x s) t + partialDeriv 0 (fun y => f (u y t)) x = 0) ∧
      (∀ t ∈ Ioo 0 T,
        deriv γ t * (uPlus (EuclideanSpace.single 0 (γ t)) t -
          uMinus (EuclideanSpace.single 0 (γ t)) t) =
        f (uPlus (EuclideanSpace.single 0 (γ t)) t) -
          f (uMinus (EuclideanSpace.single 0 (γ t)) t)) := by
  let W := state u
  let m := state uMinus ∘ shift γ
  let v := state uPlus ∘ shift γ
  have hW := state_reg hγ hMinus hPlus hMinus_eq hPlus_eq
  have lift (a b : ℝ) :
      ContDiffOn ℝ 1 (fun p : plane => (lineIsometry (shift γ p).1, p.2)) (rect a b T) :=
    (lineIsometry.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (shift_diff hγ a b))).prodMk contDiff_snd.contDiffOn
  have hm (R : ℝ) (_ : 0 < R) : ContDiffOn ℝ 1 m (rect (-R) 0 T) := by
    apply hMinus.comp (lift (-R) 0)
    intro p hp
    exact ⟨hp.2, by simpa [shift] using hp.1.2⟩
  have hv (R : ℝ) (_ : 0 < R) : ContDiffOn ℝ 1 v (rect 0 R T) := by
    apply hPlus.comp (lift 0 R)
    intro p hp
    exact ⟨hp.2, by simpa [shift] using hp.1.1⟩
  have em (y t : ℝ) (ht : t ∈ Ico 0 T) (hy : y < 0) : m (y,t) = W (shift γ (y,t)) :=
    (hMinus_eq _ t ht (by simpa [shift] using hy)).symm
  have ev (y t : ℝ) (ht : t ∈ Ico 0 T) (hy : 0 < y) : v (y,t) = W (shift γ (y,t)) :=
    (hPlus_eq _ t ht (by simpa [shift] using hy)).symm
  have hres (p : plane) (hp : p ∈ away T γ) := residual_eq
    ((hW.contDiffAt ((open_away hγ).mem_nhds hp)).differentiableAt one_ne_zero)
    (hf.differentiable one_ne_zero _)
  have hj (t : ℝ) (ht : t ∈ Ioo 0 T) : jump T γ f m v t = 0 ↔
      deriv γ t * (uPlus (EuclideanSpace.single 0 (γ t)) t -
        uMinus (EuclideanSpace.single 0 (γ t)) t) =
        f (uPlus (EuclideanSpace.single 0 (γ t)) t) -
          f (uMinus (EuclideanSpace.single 0 (γ t)) t) := by
    simp only [jump, speed, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      m, v, Function.comp_apply, state, shift, zero_add, lineIsometry_single, sub_eq_zero]
  constructor
  · intro hw
    have hw' (k : plane → ℝ) (hk : tests T k) : action T W f k = 0 := by
      have φ := test_back hk
      have hh := (action_chart T u f φ.1).trans (hw.2.2.2 _ φ)
      have he : (k ∘ chart.symm) ∘ chart = k := by funext p; simp
      rwa [he] at hh
    have hpde := bulk_of_weak (open_away hγ) hW hf hw'
    constructor
    · intro x t ht hx
      let p : plane := (lineIsometry.symm x,t)
      have hp : p ∈ away T γ := ⟨ht, by simpa only [p, lineIsometry_symm_apply] using hx⟩
      simpa only [p, lineIsometry.apply_symm_apply] using (hres p hp).symm.trans (hpde p hp)
    · have hmc : ContinuousOn (fun t : ℝ => m (0,t)) (Icc 0 T) :=
        (hm 1 one_pos).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ ht => ⟨⟨by norm_num, le_rfl⟩, ht⟩
      have hvc : ContinuousOn (fun t : ℝ => v (0,t)) (Icc 0 T) :=
        (hv 1 one_pos).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ ht => ⟨⟨le_rfl, by norm_num⟩, ht⟩
      have hJ : ContinuousOn (jump T γ f m v) (Icc 0 T) :=
        ((speed_cont hT hγ).mul (hvc.sub hmc)).sub
        ((hf.continuous.comp_continuousOn hvc).sub (hf.continuous.comp_continuousOn hmc))
      intro t ht
      apply (hj t ht).mp
      exact jump_of_actions hT hγ.continuousOn hJ (fun k hk =>
        (shock_balance hT hγ hf hk hW hpde hm hv em ev).symm.trans (hw' k hk)) t ht
  · rintro ⟨hbulk, hshock⟩
    have hflux : ContDiff ℝ 1 (fun s => lineIsometry (f s)) :=
      lineIsometry.toContinuousLinearEquiv.contDiff.comp hf
    simp_rw [lineIsometry_single] at hflux
    refine ⟨hflux.locallyLipschitz, hu₀, hu, ?_⟩
    intro φ hφ
    have hbulk' (p : plane) (hp : p ∈ away T γ) : residual W f p = 0 :=
      (hres p hp).trans (hbulk _ _ hp.1 (by simpa only [lineIsometry_apply] using hp.2))
    rw [← action_chart T u f hφ.1, shock_balance hT hγ hf (test_comp hφ) hW hbulk' hm hv em ev]
    trans ∫ t in (0 : ℝ)..T, (0 : ℝ)
    · apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro t ht
      change jump T γ f m v t * _ = 0
      rw [(hj t ht).mpr (hshock t ht), zero_mul]
    · simp

end MathlibExt.Analysis.RankineHugoniotWanted
