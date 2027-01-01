/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.PairedEnergy
import MathlibExt.Analysis.AMR22Problem2070.Weyl
import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathlibExt.Analysis.Complex.PrimitiveSimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Convex.Contractible

/-!
# Local coordinates for a weakly holomorphic differential

Use the lower coordinate on both sides of the seam. The real Jacobian in the area integral
cancels one conjugated complex derivative from the test and one from the differential.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex Filter MeasureTheory Set Topology Metric
open scoped ContDiff ComplexConjugate
open MathlibExt.Analysis.Complex.HartogsWanted

/-- A holomorphic change from the upper coordinate to the lower one with holomorphic inverse,
nonzero derivative, and preservation of membership in the open upper half-plane. Its trace at
real source points is `φ`. Whenever `φ x` belongs to the target, `x` belongs to the source. -/
structure Chart (φ : ℝ → ℝ) (e : OpenPartialHomeomorph ℂ ℂ) : Prop where
  analytic : ∀ z ∈ e.source, AnalyticAt ℂ e z
  inverse : ∀ w ∈ e.target, AnalyticAt ℂ e.symm w
  regular : ∀ z ∈ e.source, deriv e z ≠ 0
  side : ∀ z ∈ e.source, 0 < (e z).im ↔ 0 < z.im
  trace : ∀ x : ℝ, (x : ℂ) ∈ e.source → e x = φ x
  covers : ∀ x : ℝ, (φ x : ℂ) ∈ e.target → (x : ℂ) ∈ e.source

variable {φ : ℝ → ℝ} {e : OpenPartialHomeomorph ℂ ℂ} {q g : ℂ → ℂ}

private lemma jacobian {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z) :
    |(fderiv ℝ u z).det| = ‖deriv u z‖ ^ 2 := by
  rw [hu.hasDerivAt.complexToReal_fderiv.fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  suffices |normSq (deriv u z)| = ‖deriv u z‖ ^ 2 by
    simpa [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI, normSq_apply,
      sub_neg_eq_add] using this
  rw [abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]

private lemma chain {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z)
    (hg : DifferentiableAt ℝ g (u z)) :
    barDeriv (g ∘ u) z = conj (deriv u z) * barDeriv g (u z) := by
  rw [← barDerivAlong_one g, ← barDerivAlong_smul_right]
  simp only [barDeriv, barDerivAlong, fderiv_comp z hg (hu.restrictScalars ℝ),
    hu.hasDerivAt.complexToReal_fderiv.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    smul_eq_mul, mul_one, one_apply_eq_self, mul_comm I]

private lemma bar_zero {z : ℂ} (hz : z ∉ tsupport g) : barDeriv g z = 0 := by
  have he : g =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hz] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  rw [← barDerivAlong_one, he.barDerivAlong_eq, barDerivAlong_one]
  exact barDeriv_eq_zero_of_differentiableAt (differentiableAt_const _)

private lemma bar_int (hq : LocallyIntegrable q volume) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : Integrable (fun z => q z * barDeriv g z) volume := by
  have hd := hg.continuous_fderiv (by decide)
  have hb : Continuous (barDeriv g) := continuous_const.mul ((hd.clm_apply continuous_const).add
    (continuous_const.mul (hd.clm_apply continuous_const)))
  exact hq.integrable_smul_right_of_hasCompactSupport hb
    ((hc.fderiv ℝ).comp_left (g := fun l : ℂ →L[ℝ] ℂ => (2 : ℂ)⁻¹ * (l 1 + I * l I)) (by simp))

private lemma pull_test (he : Chart φ e) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ e.target) :
    ∃ u : ℂ → ℂ, Test φ (u, g) ∧ tsupport u ⊆ e.source ∧
      ∀ z ∈ e.source, barDeriv u z = conj (deriv e z) * barDeriv g (e z) := by
  let u := e.source.indicator (g ∘ e)
  have hk : IsCompact (e.symm '' tsupport g) :=
    (show IsCompact (tsupport g) from hc).image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hu : tsupport u ⊆ e.symm '' tsupport g := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    by_cases h : z ∈ e.source
    · have hne : g (e z) ≠ 0 := by simpa [u, h, Function.mem_support] using hz
      exact ⟨e z, subset_closure hne, e.left_inv h⟩
    · exact False.elim (hz (indicator_of_notMem h _))
  have hus : tsupport u ⊆ e.source := hu.trans (image_subset_iff.mpr fun _ h => e.map_target (hs h))
  have huv (z : ℂ) (hz : z ∈ e.source) : u =ᶠ[𝓝 z] g ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz] with x hx
    exact indicator_of_mem hx _
  have hdu : ContDiff ℝ 2 u := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ e.source
    · exact (hg.contDiffAt.comp z ((he.analytic z hz).restrictScalars.contDiffAt))
        |>.congr_of_eventuallyEq (huv z hz)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds
        (show z ∉ tsupport u from fun ht => hz (hus ht))] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
  refine ⟨u, ⟨hdu, hg, hk.of_isClosed_subset (isClosed_tsupport _) hu, hc, ?_⟩, hus, ?_⟩
  · intro x
    by_cases hx : (x : ℂ) ∈ e.source
    · exact (huv _ hx).self_of_nhds.trans (congrArg g (he.trace x hx))
    · change u x = g (φ x)
      rw [show u x = 0 from indicator_of_notMem hx _]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (he.covers x (hs h)))).symm
  · intro z hz
    rw [← barDerivAlong_one, (huv z hz).barDerivAlong_eq, barDerivAlong_one]
    exact chain (he.analytic z hz).differentiableAt (hg.differentiable (by decide) _)

private def push (e : OpenPartialHomeomorph ℂ ℂ) (q : ℂ → ℂ) (w : ℂ) : ℂ :=
  q (e.symm w) / deriv e (e.symm w)

private lemma cancel (he : Chart φ e) (q : ℂ → ℂ) {z : ℂ} (hz : z ∈ e.source) (a : ℂ) :
    |(fderiv ℝ e z).det| • (push e q (e z) * a) = q z * (conj (deriv e z) * a) := by
  rw [jacobian (he.analytic z hz).differentiableAt, real_smul, ← normSq_eq_norm_sq,
    ← mul_conj, push, e.left_inv hz]
  have hn := he.regular z hz
  field_simp

private lemma push_local (he : Chart φ e) (hq : LocallyIntegrable q volume) :
    LocallyIntegrableOn (push e q) e.target volume := by
  rw [locallyIntegrableOn_iff e.open_target.isLocallyClosed]
  intro K hK hk
  have hs : e.symm '' K ⊆ e.source := image_subset_iff.mpr fun _ h => e.map_target (hK h)
  have hc := hk.image_of_continuousOn (e.symm.continuousOn.mono hK)
  have hE : e '' (e.symm '' K) = K := by
    rw [image_image]
    exact image_congr (show EqOn (e ∘ e.symm) id K from fun w hw => e.right_inv (hK hw))
      |>.trans (image_id _)
  rw [← hE, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hc.measurableSet
    (f' := fderiv ℝ e) (fun z hz => ((he.analytic z (hs hz)).differentiableAt.restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt) (e.injOn.mono hs)]
  have hct : ContinuousOn (fun z => conj (deriv e z)) (e.symm '' K) :=
    fun z hz => (continuous_star.continuousAt.comp
      (he.analytic z (hs hz)).deriv.continuousAt).continuousWithinAt
  have hi := ((hq.locallyIntegrableOn _).mul_continuousOn hct hc.isClosed.isLocallyClosed)
    |>.integrableOn_isCompact hc
  refine hi.congr_fun ?_ hc.measurableSet
  intro z hz
  simpa only [mul_one] using (cancel he q (hs hz) 1).symm

private lemma push_weak (he : Chart φ e) (hq : LocallyIntegrable q volume)
    (hw : WeaklyHolomorphic φ q) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ e.target) :
    (∫ z in e.target, join (push e q, q) z * barDeriv g z) = 0 := by
  classical
  obtain ⟨u, hu, hus, hdu⟩ := pull_test he hg hc hs
  let U := {z : ℂ | 0 < z.im}
  have hU : MeasurableSet U := (isOpen_im_gt 0).measurableSet
  let v (z : ℂ) := push e q z * barDeriv g z
  let a (z : ℂ) := q z * barDeriv u z
  let b (z : ℂ) := q z * barDeriv g z
  have hj (z : ℂ) (hz : z ∈ e.source) :
      |(fderiv ℝ e z).det| • (U.indicator v (e z)) = U.indicator a z := by
    by_cases hx : z ∈ U
    · rw [indicator_of_mem ((he.side z hz).mpr hx), indicator_of_mem hx]
      change |(fderiv ℝ e z).det| • (push e q (e z) * barDeriv g (e z)) = q z * barDeriv u z
      rw [hdu z hz, cancel he q hz]
    · rw [indicator_of_notMem (mt (he.side z hz).mp hx), indicator_of_notMem hx, smul_zero]
  have ha : Integrable a volume := bar_int hq hu.1 hu.2.2.1
  have hb : Integrable b volume := bar_int hq hg hc
  have hde (z : ℂ) (hz : z ∈ e.source) :=
    ((he.analytic z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have hi : IntegrableOn (U.indicator v) e.target volume := by
    rw [← e.image_source_eq_target, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume e.open_source.measurableSet (fun z hz => (hde z hz).hasFDerivWithinAt) e.injOn]
    exact (ha.indicator hU).integrableOn.congr_fun (fun z hz => (hj z hz).symm)
      e.open_source.measurableSet
  have h₁ : (∫ z in e.target, U.indicator v z) = ∫ z, U.indicator a z := by
    rw [integral_target_eq_integral_abs_det_fderiv_smul volume hde,
      setIntegral_congr_fun e.open_source.measurableSet (show EqOn _ (U.indicator a) e.source
        from fun z hz => hj z hz)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [indicator, a, bar_zero (g := u) (z := z) (fun h => hz (hus h))]
  have h₂ : (∫ z in e.target, Uᶜ.indicator b z) = ∫ z, Uᶜ.indicator b z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp [indicator, b, bar_zero (g := g) (z := z) (fun h => hz (hs h))]
  have h₃ (z : ℂ) : join (push e q, q) z * barDeriv g z =
      U.indicator v z + Uᶜ.indicator b z := by
    by_cases hz : 0 < z.im <;> simp [join, U, v, b, indicator, hz]
  have h₄ (z : ℂ) : U.indicator a z + Uᶜ.indicator b z = q z * D I (u, g) z := by
    by_cases hz : 0 < z.im <;> simp [U, a, b, D, partialD, join, barDeriv, indicator, hz]
  simp_rw [h₃]
  rw [integral_add hi (hb.indicator hU.compl).integrableOn, h₁, h₂,
    ← integral_add (ha.indicator hU) (hb.indicator hU.compl)]
  simp_rw [h₄]
  exact hw (u, g) hu

/-- A locally integrable weakly holomorphic coefficient has a holomorphic representative
in the lower coordinate of a chart. In the upper half its coefficient is divided by the
coordinate derivative, and on and below the real line it is unchanged, almost everywhere. -/
private theorem Chart.representative (he : Chart φ e) (hq : LocallyIntegrable q volume)
    (hw : WeaklyHolomorphic φ q) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F e.target ∧
      F =ᵐ[volume.restrict e.target] join (fun w => q (e.symm w) / deriv e (e.symm w), q) := by
  refine holomorphic_of_weak e.open_target ?_ (fun _ => push_weak he hq hw)
  rw [locallyIntegrableOn_iff e.open_target.isLocallyClosed]
  intro K hK hk
  have hi := (push_local he hq).integrableOn_compact_subset hK hk
  have hj := hq.integrableOn_isCompact hk
  exact Integrable.piecewise (isOpen_im_gt 0).measurableSet.nullMeasurableSet
    (show Integrable _ (volume.restrict K) from hi).integrableOn
    (show Integrable _ (volume.restrict K) from hj).integrableOn

private lemma half_primitive (hw : WeaklyHolomorphic φ q) (hq : LocallyIntegrable q volume)
    {S : Set ℂ} (ho : IsOpen S) (hc : Convex ℝ S) (hn : S.Nonempty)
    (hr : ∀ x : ℝ, (x : ℂ) ∉ S) : ∃ P : ℂ → ℂ, DifferentiableOn ℂ P S ∧
      deriv P =ᵐ[volume.restrict S] q := by
  let e := OpenPartialHomeomorph.ofSet S ho
  have he : Chart φ e := by
    refine ⟨fun _ _ => analyticAt_id, fun _ _ => analyticAt_id, ?_, fun _ _ => Iff.rfl,
      fun x hx => (hr x hx).elim, fun x hx => (hr (φ x) hx).elim⟩
    intro z _
    simp [e]
  obtain ⟨F, hd, ha⟩ := he.representative hq hw
  let _ := hc.contractibleSpace hn
  obtain ⟨P, hp⟩ := hd.isExactOn_of_isSimplyConnected ho (by
    change SimplyConnectedSpace S
    infer_instance)
  refine ⟨P, fun z hz => (hp z hz).differentiableAt.differentiableWithinAt, ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet, ha] with z hz h
  rw [(hp z hz).deriv, h]
  simp [join, e]

private lemma pull_ae (he : Chart φ e) {p : ℂ → Prop}
    (ha : ∀ᵐ w ∂volume.restrict e.target, p w) :
    ∀ᵐ z ∂volume.restrict e.source, p (e z) := by
  let s := {w | ¬ (w ∈ e.target → p w)}
  have hs : volume s = 0 := ae_iff.mp ((ae_restrict_iff' e.open_target.measurableSet).mp ha)
  have ht : s ⊆ e.target := fun w hw => by_contra fun hn => hw fun h => (hn h).elim
  have hd : DifferentiableOn ℝ e.symm s := fun w hw =>
    ((he.inverse w (ht hw)).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  rw [ae_restrict_iff' e.open_source.measurableSet, ae_iff]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd hs)
  intro z hz
  have h : z ∈ e.source := by_contra fun hn => hz fun h => (hn h).elim
  exact ⟨e z, fun h' => hz fun _ => h' (e.map_source h), e.left_inv h⟩

private lemma upper_ae {F : ℂ → ℂ} (he : Chart φ e)
    (ha : F =ᵐ[volume.restrict e.target] join (push e q, q)) :
    (fun z => F (e z) * deriv e z) =ᵐ[volume.restrict (e.source ∩ {z : ℂ | 0 < z.im})] q := by
  have h := pull_ae he (p := fun w => F w = join (push e q, q) w) ha
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left h,
    ae_restrict_mem (e.open_source.inter (isOpen_im_gt 0)).measurableSet] with z hz hmem
  rw [hz, join, ite_eq_left ((he.side z hmem.1).mpr hmem.2)]
  change push e q (e z) * deriv e z = q z
  rw [push, e.left_inv hmem.1, div_mul_cancel₀ _ (he.regular z hmem.1)]

private lemma lower_ae {F : ℂ → ℂ}
    (ha : F =ᵐ[volume.restrict e.target] join (push e q, q)) :
    F =ᵐ[volume.restrict (e.target ∩ {z : ℂ | z.im < 0})] q := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left ha,
    ae_restrict_mem (e.open_target.inter (isOpen_im_lt 0)).measurableSet] with z hz hmem
  rw [hz, join, ite_eq_right (not_lt.mpr (le_of_lt hmem.2))]

private def extend (S : Set ℂ) (P : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[S] z) P

private lemma extend_eq {S : Set ℂ} {P : ℂ → ℂ} (ho : IsOpen S)
    (hd : DifferentiableOn ℂ P S) {z : ℂ} (hz : z ∈ S) : extend S P =ᶠ[𝓝 z] P := by
  filter_upwards [ho.mem_nhds hz] with w hw
  have : NeBot (𝓝[S] w) := nhdsWithin_neBot_of_mem hw
  exact (hd.continuousOn w hw).tendsto.limUnder_eq

private lemma extend_germ {S : Set ℂ} {P V : ℂ → ℂ} (ho : IsOpen S) (hc : Convex ℝ S)
    (hp : DifferentiableOn ℂ P S) (ha : deriv P =ᵐ[volume.restrict S] q)
    {z : ℂ} (hv : AnalyticAt ℂ V z) {T : Set ℂ} (ht : T ∈ 𝓝 z)
    (he : deriv V =ᵐ[volume.restrict (T ∩ S)] q) :
    ∃ a : ℂ, ∀ᶠ w in 𝓝 z, w ∈ closure S → extend S P w = V w + a := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hv.eventually_analyticAt)
  have hV : DifferentiableOn ℂ V (ball z r) :=
    fun w hw => (hb hw).2.differentiableAt.differentiableWithinAt
  have hU : IsOpen (ball z r ∩ S) := isOpen_ball.inter ho
  have h₁ : DifferentiableOn ℂ P (ball z r ∩ S) := hp.mono inter_subset_right
  have h₂ : DifferentiableOn ℂ V (ball z r ∩ S) := hV.mono inter_subset_left
  have heq : deriv P =ᵐ[volume.restrict (ball z r ∩ S)] deriv V :=
    (show deriv P =ᵐ[volume.restrict (ball z r ∩ S)] q from
      ae_restrict_of_ae_restrict_of_subset inter_subset_right ha).trans
      (ae_restrict_of_ae_restrict_of_subset (show ball z r ∩ S ⊆ T ∩ S from
        fun _ h => ⟨(hb h.1).1, h.2⟩) he.symm)
  have ht' := Measure.eqOn_of_ae_eq heq (h₁.deriv hU).continuousOn (h₂.deriv hU).continuousOn
    (by rw [hU.interior_eq]; exact subset_closure)
  obtain ⟨a, he'⟩ := hU.exists_eq_add_of_deriv_eq ((convex_ball z r).inter hc).isPreconnected
    h₁ h₂ ht'
  refine ⟨a, ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  intro hs
  have : NeBot (𝓝[S] w) := mem_closure_iff_nhdsWithin_neBot.mp hs
  have hcn : ContinuousAt (fun t => V t + a) w :=
    (hV.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).add continuousAt_const
  have he'' : (fun t => V t + a) =ᶠ[𝓝[S] w] P := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw), self_mem_nhdsWithin]
      with t ht₁ ht₂
    exact (he' ⟨ht₁, ht₂⟩).symm
  exact (hcn.continuousWithinAt.tendsto.congr' he'').limUnder_eq

private lemma primitive_germ (he : Chart φ e) (hq : LocallyIntegrable q volume)
    (hw : WeaklyHolomorphic φ q) {x : ℝ} (hx : (x : ℂ) ∈ e.source)
    {P Q : ℂ → ℂ} (hp : DifferentiableOn ℂ P {z : ℂ | 0 < z.im})
    (hp' : deriv P =ᵐ[volume.restrict {z : ℂ | 0 < z.im}] q)
    (hl : DifferentiableOn ℂ Q {z : ℂ | z.im < 0})
    (hl' : deriv Q =ᵐ[volume.restrict {z : ℂ | z.im < 0}] q) :
    ∃ (V : ℂ → ℂ) (a b : ℂ), AnalyticAt ℂ V (φ x) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → extend {z : ℂ | 0 < z.im} P z = V (e z) + a) ∧
      (∀ᶠ w in 𝓝 (φ x : ℂ), w.im ≤ 0 → extend {w : ℂ | w.im < 0} Q w = V w + b) := by
  have ht : (φ x : ℂ) ∈ e.target := he.trace x hx ▸ e.map_source hx
  obtain ⟨F, hd, ha⟩ := he.representative hq hw
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.open_target _ ht
  let B := ball (φ x : ℂ) r
  have hB : (φ x : ℂ) ∈ B := mem_ball_self hr
  obtain ⟨V, hv⟩ := (hd.mono hb).isExactOn_ball
  have han : AnalyticAt ℂ V (φ x) :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hv w hw).differentiableAt.differentiableWithinAt)
      isOpen_ball _ hB
  have hu : AnalyticAt ℂ (V ∘ e) x :=
    (show AnalyticAt ℂ V (e x) by rw [he.trace x hx]; exact han).comp (he.analytic _ hx)
  let T := e.source ∩ e ⁻¹' B
  have ht' : T ∈ 𝓝 (x : ℂ) := inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx) (isOpen_ball.mem_nhds (show e x ∈ B by rw [he.trace x hx]; exact hB)))
  have hu' : deriv (V ∘ e) =ᵐ[volume.restrict (T ∩ {z : ℂ | 0 < z.im})] q := by
    have ho : IsOpen T := isOpen_iff_mem_nhds.mpr fun z hz =>
      inter_mem (e.open_source.mem_nhds hz.1) ((e.continuousAt hz.1) (isOpen_ball.mem_nhds hz.2))
    filter_upwards [ae_restrict_mem (ho.inter (isOpen_im_gt 0)).measurableSet,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter (show T ⊆ e.source from
        inter_subset_left) Subset.rfl)
        (upper_ae (q := q) he ha)] with z hz hz'
    exact ((hv _ hz.1.2).comp z (he.analytic z hz.1.1).differentiableAt.hasDerivAt).deriv.trans hz'
  have hv' : deriv V =ᵐ[volume.restrict (B ∩ {z : ℂ | z.im < 0})] q := by
    filter_upwards [ae_restrict_mem (isOpen_ball.inter (isOpen_im_lt 0)).measurableSet,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter hb Subset.rfl)
        (lower_ae (e := e) (q := q) ha)] with z hz hz'
    exact (hv z hz.1).deriv.trans hz'
  obtain ⟨a, ha'⟩ := extend_germ (isOpen_im_gt 0) (convex_halfSpace_im_gt 0) hp hp' hu ht' hu'
  obtain ⟨b, hb'⟩ := extend_germ (isOpen_im_lt 0) (convex_halfSpace_im_lt 0) hl hl' han
    (isOpen_ball.mem_nhds hB) hv'
  rw [closure_setOfPred_lt_im] at ha'
  rw [closure_setOfPred_im_lt] at hb'
  exact ⟨V, a, b, han, ha', hb'⟩

/-- A pair holomorphic on the two open half-planes with equal traces at `x` and `φ x`.
In every seam chart, a common holomorphic germ gives both functions near these points
on their respective closed half-planes. -/
structure HolomorphicPair (φ : ℝ → ℝ) (W : Pair) : Prop where
  above : DifferentiableOn ℂ W.1 {z : ℂ | 0 < z.im}
  below : DifferentiableOn ℂ W.2 {z : ℂ | z.im < 0}
  matchEq : ∀ x : ℝ, W.1 x = W.2 (φ x)
  germ : ∀ (x : ℝ) (e : OpenPartialHomeomorph ℂ ℂ), Chart φ e → (x : ℂ) ∈ e.source →
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V (φ x) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → W.1 z = V (e z)) ∧
      (∀ᶠ z in 𝓝 (φ x : ℂ), z.im ≤ 0 → W.2 z = V z)

/-- A locally integrable weakly holomorphic differential for a continuous boundary identification
with charts at every real point admits a common primitive. Its derivatives equal the given
coefficient almost everywhere in the two open half-planes. -/
theorem exists_primitive (hφ : Continuous φ)
    (hc : ∀ x : ℝ, ∃ e : OpenPartialHomeomorph ℂ ℂ, Chart φ e ∧ (x : ℂ) ∈ e.source)
    (hq : LocallyIntegrable q volume) (hw : WeaklyHolomorphic φ q) :
    ∃ W : Pair, HolomorphicPair φ W ∧
      deriv W.1 =ᵐ[volume.restrict {z : ℂ | 0 < z.im}] q ∧
      deriv W.2 =ᵐ[volume.restrict {z : ℂ | z.im < 0}] q := by
  obtain ⟨P, hp, hp'⟩ := half_primitive hw hq (isOpen_im_gt 0) (convex_halfSpace_im_gt 0)
    ⟨I, by simp⟩ (fun x => by simp)
  obtain ⟨Q, hl, hl'⟩ := half_primitive hw hq (isOpen_im_lt 0) (convex_halfSpace_im_lt 0)
    ⟨-I, by simp⟩ (fun x => by simp)
  let A := extend {z : ℂ | 0 < z.im} P
  let B := extend {z : ℂ | z.im < 0} Q
  let d (x : ℝ) := A x - B (φ x)
  have hlocal : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨e, he, hx⟩ := hc x
    obtain ⟨V, a, b, _, hu, hd⟩ := primitive_germ he hq hw hx hp hp' hl hl'
    have ha : ∀ᶠ t in 𝓝 x, d t = a - b := by
      filter_upwards [(continuous_ofReal.tendsto x).eventually hu,
        ((continuous_ofReal.comp hφ).tendsto x).eventually hd,
        (continuous_ofReal.tendsto x).eventually (e.open_source.eventually_mem hx)]
        with t h₁ h₂ h₃
      change extend _ P t - extend _ Q (φ t) = _
      simp only [Function.comp_apply] at h₂
      rw [h₁ (by simp), h₂ (by simp), he.trace t h₃, add_sub_add_left_eq_sub]
    exact ha.mono fun _ ht => ht.trans ha.self_of_nhds.symm
  have hconst (x : ℝ) : d x = d 0 := congrFun (hlocal.eq_const 0) x
  have hm (x : ℝ) : A x = B (φ x) + d 0 := by
    rw [← hconst x]
    unfold d
    abel
  refine ⟨(A, fun z => B z + d 0), ⟨?_, ?_, hm, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ((hp.differentiableAt ((isOpen_im_gt 0).mem_nhds hz)).congr_of_eventuallyEq
      (extend_eq (isOpen_im_gt 0) hp hz)).differentiableWithinAt
  · intro z hz
    exact (((hl.differentiableAt ((isOpen_im_lt 0).mem_nhds hz)).congr_of_eventuallyEq
      (extend_eq (isOpen_im_lt 0) hl hz)).add_const (d 0)).differentiableWithinAt
  · intro x e he hx
    obtain ⟨V, a, b, han, hu, hd⟩ := primitive_germ he hq hw hx hp hp' hl hl'
    have heq : a = b + d 0 := by
      have h₁ : A x = V (e x) + a := hu.self_of_nhds (by simp)
      have h₂ : B (φ x) = V (φ x) + b := hd.self_of_nhds (by simp)
      rw [he.trace x hx, hm x, h₂, add_assoc] at h₁
      exact (add_left_cancel h₁).symm
    refine ⟨fun w => V w + a, han.add analyticAt_const, hu, ?_⟩
    filter_upwards [hd] with z hz hle
    rw [show B z = V z + b from hz hle, add_assoc, heq]
  · filter_upwards [ae_restrict_mem (isOpen_im_gt 0).measurableSet, hp'] with z hz hz'
    exact (extend_eq (isOpen_im_gt 0) hp hz).deriv_eq.trans hz'
  · filter_upwards [ae_restrict_mem (isOpen_im_lt 0).measurableSet, hl'] with z hz hz'
    exact (deriv_add_const (f := B) (x := z) (d 0)).trans
      ((extend_eq (isOpen_im_lt 0) hl hz).deriv_eq.trans hz')

end MathlibExt.Analysis.ConformalWelding
