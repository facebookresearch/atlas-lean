/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# Length-area and local energy comparison
-/

@[expose] public section

/-!
## A length-area estimate in the plane

If each circle of a round annulus meets both `{U ≤ 0}` and `{1 ≤ U}`, then the Dirichlet energy of
`U` on a set carrying its gradient is bounded below by the inverse of the area of this set. Summed
over functions whose gradients have disjoint supports, this gives a convergence statement.
-/

section

open MeasureTheory Set Metric Real
open scoped ENNReal

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem ofReal_sub_le_lintegral_circle {U : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {O : Set ℂ}
    (hO : IsOpen O) (hU : ContDiffOn ℝ 1 U O) (hs : sphere z₀ r ⊆ O) {p q : ℂ}
    (hp : p ∈ sphere z₀ r) (hq : q ∈ sphere z₀ r) :
    ENNReal.ofReal (U q - U p) ≤
      ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r * ‖fderiv ℝ U (z₀ + r * Complex.exp (θ * Complex.I))‖ₑ := by
  set γ : ℝ → ℂ := fun θ => z₀ + r * Complex.exp (θ * Complex.I) with hγ
  have hγs : ∀ θ, γ θ ∈ sphere z₀ r := fun θ => by
    simp [hγ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hγd : ∀ θ : ℝ, HasDerivAt γ (r * (Complex.exp (θ * Complex.I) * Complex.I)) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
    exact ((h1.cexp).const_mul (r : ℂ)).const_add z₀
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun θ => (hγd θ).continuousAt
  have hUd : ∀ θ, HasDerivAt (U ∘ γ)
      (fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))) θ := fun θ => by
    have hd : DifferentiableAt ℝ U (γ θ) :=
      ((hU.differentiableOn one_ne_zero) _ (hs (hγs θ))).differentiableAt
        (hO.mem_nhds (hs (hγs θ)))
    exact hd.hasFDerivAt.comp_hasDerivAt θ (hγd θ)
  have hfc : ContinuousOn (fderiv ℝ U) O := hU.continuousOn_fderiv_of_isOpen hO le_rfl
  have hfcγ : Continuous fun θ => fderiv ℝ U (γ θ) :=
    hfc.comp_continuous hγc fun θ => hs (hγs θ)
  have hdc : Continuous fun θ : ℝ =>
      fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I)) :=
    hfcγ.clm_apply (by fun_prop)
  -- points of the circle have an angle in `[-π, π]`
  have hang : ∀ x ∈ sphere z₀ r, ∃ θ ∈ Icc (-π) π, γ θ = x := fun x hx => by
    refine ⟨Complex.arg (x - z₀), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
    have hn : ‖x - z₀‖ = r := by simpa [dist_eq_norm] using hx
    have := Complex.norm_mul_exp_arg_mul_I (x - z₀)
    rw [hn] at this
    simp [hγ, this]
  obtain ⟨θp, hθp, rfl⟩ := hang p hp
  obtain ⟨θq, hθq, rfl⟩ := hang q hq
  have hftc : U (γ θq) - U (γ θp) =
      ∫ θ in θp..θq, fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I)) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hUd θ)
      (hdc.intervalIntegrable _ _)).symm
  have hnorm : ∀ θ : ℝ, ‖fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))‖ₑ ≤
      ENNReal.ofReal r * ‖fderiv ℝ U (γ θ)‖ₑ := fun θ => by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ U (γ θ))
      ((r : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I))
    have h2 : ‖(r : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)‖ = r := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    rw [h2, mul_comm (‖fderiv ℝ U (γ θ)‖)] at h1
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal (U (γ θq) - U (γ θp))
      ≤ ENNReal.ofReal ‖U (γ θq) - U (γ θp)‖ := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ‖∫ θ in θp..θq, fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))‖ₑ := by
        rw [hftc, ofReal_norm]
    _ ≤ ∫⁻ θ in uIoc θp θq,
          ‖fderiv ℝ U (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))‖ₑ := by
        rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal r * ‖fderiv ℝ U (γ θ)‖ₑ := by
        refine (lintegral_mono fun θ => hnorm θ).trans (lintegral_mono_set ?_)
        exact Ioc_subset_Ioc (le_min hθp.1 hθq.1) (max_le hθp.2 hθq.2)
    _ = _ := by rw [restrict_Ioo_eq_restrict_Ioc]

theorem ofReal_sub_le_lintegral_annulus {U : ℂ → ℝ} {z₀ : ℂ} {η₁ η₂ : ℝ} (h0 : 0 < η₁)
    {O : Set ℂ} (hO : IsOpen O) (hU : ContDiffOn ℝ 1 U O)
    (hs : ∀ r ∈ Ioo η₁ η₂, sphere z₀ r ⊆ O)
    (h : ∀ r ∈ Ioo η₁ η₂, (∃ p ∈ sphere z₀ r, U p ≤ 0) ∧ ∃ q ∈ sphere z₀ r, 1 ≤ U q) :
    ENNReal.ofReal (η₂ - η₁) ≤
      ∫⁻ z in {z | η₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < η₂}, ‖fderiv ℝ U z‖ₑ := by
  set Ann : Set ℂ := {z | η₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < η₂} with hAnn
  have hnc : Continuous fun z : ℂ => ‖z - z₀‖ := by fun_prop
  have hAo : IsOpen Ann :=
    (isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)
  have hAO : Ann ⊆ O := fun z hz => hs ‖z - z₀‖ hz (by simp)
  have hfc : ContinuousOn (fderiv ℝ U) O := hU.continuousOn_fderiv_of_isOpen hO le_rfl
  set G : ℂ → ℝ≥0∞ := Ann.indicator fun z => ‖fderiv ℝ U z‖ₑ with hG
  have hGm : Measurable G := by
    refine measurable_of_restrict_of_restrict_compl hAo.measurableSet ?_ ?_
    · have h1 : Ann.domRestrict G = Ann.domRestrict fun z => ‖fderiv ℝ U z‖ₑ :=
        funext fun z => by rw [domRestrict_apply, domRestrict_apply, hG, indicator_of_mem z.2]
      rw [h1]
      exact ((hfc.mono hAO).domRestrict.eNorm).measurable
    · have h1 : (Annᶜ).domRestrict G = fun _ => 0 :=
        funext fun z => by rw [domRestrict_apply, hG, indicator_of_notMem z.2]
      rw [h1]; exact measurable_const
  have e1 : ∫⁻ z in Ann, ‖fderiv ℝ U z‖ₑ = ∫⁻ z, G (z₀ + z) := by
    rw [lintegral_add_left_eq_self, ← lintegral_indicator hAo.measurableSet]
  have htgt : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, htgt,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · calc ENNReal.ofReal (η₂ - η₁) = ∫⁻ _ in Ioo η₁ η₂, 1 := by simp
      _ ≤ ∫⁻ r in Ioo η₁ η₂, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal r • G (z₀ + Complex.polarCoord.symm (r, θ)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
          obtain ⟨⟨p, hp, hUp⟩, q, hq, hUq⟩ := h r hr
          have hr0 : 0 < r := h0.trans hr.1
          refine le_trans ?_ ((ofReal_sub_le_lintegral_circle hr0 hO hU (hs r hr) hp hq).trans
            (lintegral_mono fun θ => ?_))
          · rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · have e2 : Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
              simp [Complex.exp_mul_I]
            have hmem : z₀ + r * Complex.exp (θ * Complex.I) ∈ Ann := by
              simp only [hAnn, mem_ofPred_eq, add_sub_cancel_left, norm_mul,
                Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hr0]
              exact hr
            simp only [e2, hG, indicator_of_mem hmem, smul_eq_mul]
            exact le_rfl
      _ ≤ _ := lintegral_mono_set fun r hr => h0.trans hr.1
  · refine Measurable.aemeasurable ?_
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul (hGm.comp ?_)
    refine measurable_const.add (Continuous.measurable ?_)
    have e3 : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [e3]
    fun_prop

/- The area formula with multiplicity: a holomorphic function which takes each value of `T` at
most `d` times on `E`, and maps `E` into `T`, has energy at most `d` times the area of `T`. -/
theorem lintegral_sq_enorm_deriv_le {F : ℂ → ℂ} {O E T : Set ℂ} (hO : IsOpen O)
    (hF : DifferentiableOn ℂ F O) (hE : MeasurableSet E) (hEO : E ⊆ O) (hT : MeasurableSet T)
    (hmaps : MapsTo F E T) {d : ℕ} (hcard : ∀ w ∈ T, (E ∩ F ⁻¹' {w}).encard ≤ d) :
    ∫⁻ z in E, ‖deriv F z‖ₑ ^ 2 ≤ d * volume T := by
  classical
  have hFd : ∀ z ∈ O, HasDerivAt F (deriv F z) z := fun z hz =>
    ((hF z hz).differentiableAt (hO.mem_nhds hz)).hasDerivAt
  have hdc : ContinuousOn (deriv F) O := (hF.deriv hO).continuousOn
  set O' : Set ℂ := O ∩ deriv F ⁻¹' {0}ᶜ with hO'
  have hO'o : IsOpen O' := hdc.isOpen_inter_preimage hO isOpen_compl_singleton
  -- local injectivity where the derivative does not vanish
  have hloc : ∀ z ∈ O', ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn F V := by
    rintro z ⟨hzO, hz⟩
    have hsd : HasStrictDerivAt F (deriv F z) z :=
      ((hF.analyticAt (hO.mem_nhds hzO)).hasStrictDerivAt)
    obtain ⟨V, hV, hinj⟩ : ∃ V ∈ nhds z, InjOn F V := by
      let e := (hsd.hasStrictFDerivAt_equiv hz).toOpenPartialHomeomorph F
      exact ⟨e.source, e.open_source.mem_nhds
        (hsd.hasStrictFDerivAt_equiv hz).mem_toOpenPartialHomeomorph_source, e.injOn⟩
    obtain ⟨V', hV', hV'o, hzV'⟩ := _root_.mem_nhds_iff.1 hV
    exact ⟨V', hV'o, hzV', hinj.mono hV'⟩
  choose! V hVo hVz hVinj using hloc
  obtain ⟨t, htO, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := O') (f := V)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hVo z hz).mem_nhds (hVz z hz))
  -- a sequence of open sets on which `F` is injective
  obtain ⟨W, hWo, hWinj, hWc⟩ : ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, InjOn F (W n)) ∧
      O' ⊆ ⋃ n, W n := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ => injOn_empty _, by simpa using hcover⟩
    · obtain ⟨g, rfl⟩ := htc.exists_eq_range hne
      refine ⟨fun n => V (g n), fun n => hVo _ (htO ⟨n, rfl⟩), fun n => hVinj _ (htO ⟨n, rfl⟩), ?_⟩
      simpa using hcover
  set D : ℕ → Set ℂ := fun n => E ∩ O' ∩ disjointed W n with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (hE.inter hO'o.measurableSet).inter
      (MeasurableSet.disjointed (fun n => (hWo n).measurableSet) n)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    ((disjoint_disjointed W) hij).mono inter_subset_right inter_subset_right
  have hDinj : ∀ n, InjOn F (D n) := fun n =>
    (hWinj n).mono (inter_subset_right.trans (disjointed_subset W n))
  have hDu : ⋃ n, D n = E ∩ O' := by
    rw [hD, ← inter_iUnion, iUnion_disjointed]
    exact inter_eq_left.2 (inter_subset_right.trans hWc)
  have hDO : ∀ n, D n ⊆ O := fun n z hz => hEO hz.1.1
  have hDim : ∀ n, MeasurableSet (F '' D n) := fun n =>
    (hDm n).image_of_continuousOn_injOn (hF.continuousOn.mono (hDO n)) (hDinj n)
  have hvol : ∀ n, ∫⁻ z in D n, ‖deriv F z‖ₑ ^ 2 = volume (F '' D n) := by
    intro n
    have key : ∀ z ∈ D n, HasFDerivWithinAt F
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ) (D n) z :=
      fun z hz => ((hFd z (hDO n hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (hDm n) key (hDinj n)]
    refine setLIntegral_congr_fun (hDm n) fun z _ => ?_
    have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).det
        = ‖deriv F z‖ ^ 2 := by
      have e1 : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).det
          = LinearMap.det ((LinearMap.toSpanSingleton ℂ ℂ (deriv F z)).restrictScalars ℝ) := rfl
      have hsm : LinearMap.toSpanSingleton ℂ ℂ (deriv F z) = (deriv F z) • LinearMap.id := by
        ext; simp [LinearMap.toSpanSingleton]
      rw [e1, LinearMap.det_restrictScalars, hsm, LinearMap.det_smul, LinearMap.det_id,
        Algebra.norm_complex_eq]
      simp [Module.finrank_self, Complex.normSq_eq_norm_sq]
    simp only [hdet, abs_of_nonneg (sq_nonneg ‖deriv F z‖)]
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hsplit : ∫⁻ z in E, ‖deriv F z‖ₑ ^ 2 = ∫⁻ z in E ∩ O', ‖deriv F z‖ₑ ^ 2 := by
    rw [← lintegral_inter_add_sdiff (fun z => ‖deriv F z‖ₑ ^ 2) E hO'o.measurableSet]
    have : ∫⁻ z in E \ O', ‖deriv F z‖ₑ ^ 2 = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (hE.diff hO'o.measurableSet)]
      · simp
      · intro z hz
        have h0 : deriv F z = 0 := by
          by_contra hne
          exact hz.2 ⟨hEO hz.1, hne⟩
        simp [h0]
    rw [this, add_zero]
  rw [hsplit, ← hDu, lintegral_iUnion hDm hDd]
  simp only [hvol]
  have hind : ∀ n, volume (F '' D n) = ∫⁻ w, (F '' D n).indicator 1 w := fun n => by
    rw [lintegral_indicator_one (hDim n)]
  simp only [hind]
  rw [← lintegral_tsum fun n => (measurable_one.indicator (hDim n)).aemeasurable]
  calc ∫⁻ w, ∑' n, (F '' D n).indicator 1 w ≤ ∫⁻ w, T.indicator (fun _ => (d : ℝ≥0∞)) w := by
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ T
        · rw [indicator_of_mem hw, tsum_eq_iSup_sum]
          refine iSup_le fun s => ?_
          simp only [indicator_apply, Pi.one_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hch : ∀ n ∈ s.filter (fun n => w ∈ F '' D n), ∃ z, z ∈ D n ∧ F z = w := by
            intro n hn; exact (Finset.mem_filter.1 hn).2
          choose! z hz using hch
          have hinj : InjOn z (s.filter fun n => w ∈ F '' D n) := by
            intro i hi j hj hij
            by_contra hne
            exact Set.disjoint_left.1 (hDd hne) (hz i hi).1 (hij ▸ (hz j hj).1)
          have hsub : (((s.filter fun n => w ∈ F '' D n).image z : Finset ℂ) : Set ℂ) ⊆
              E ∩ F ⁻¹' {w} := by
            intro x hx
            simp only [Finset.coe_image, mem_image, SetLike.mem_coe] at hx
            obtain ⟨n, hn, rfl⟩ := hx
            exact ⟨(hz n hn).1.1.1, (hz n hn).2⟩
          have hc := (encard_le_encard hsub).trans (hcard w hw)
          rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hc
          exact_mod_cast hc
        · rw [indicator_of_notMem hw]
          refine le_of_eq (tsum_eq_zero_iff.2 fun n => indicator_of_notMem ?_ _)
          rintro ⟨z, hz, rfl⟩
          exact hw (hmaps hz.1.1)
    _ = d * volume T := by rw [lintegral_indicator hT, setLIntegral_const]

/- **Length-area estimate for a sequence of annular regions.** Each function `U n`, `n ∈ S`,
takes a value at most `0` and a value at least `1` on each circle of the round annulus with centre
`z₀` and radii `η₁ < η₂`; its gradient is carried by `E n`, on which its energy is at most
`A * 2 ^ b n`; the sets `E n` are pairwise disjoint. Then the sum of `2 ^ (- b n)` converges. -/
theorem summable_of_lengthArea {S : Set ℕ} {z₀ : ℂ} {η₁ η₂ : ℝ} (h0 : 0 < η₁) (h12 : η₁ < η₂)
    {O : Set ℂ} (hO : IsOpen O) (hOs : ∀ r ∈ Ioo η₁ η₂, sphere z₀ r ⊆ O) {U : ℕ → ℂ → ℝ}
    {E : ℕ → Set ℂ} {b : ℕ → ℕ} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hU : ∀ n ∈ S, ContDiffOn ℝ 1 (U n) O)
    (h : ∀ n ∈ S, ∀ r ∈ Ioo η₁ η₂, (∃ p ∈ sphere z₀ r, U n p ≤ 0) ∧ ∃ q ∈ sphere z₀ r, 1 ≤ U n q)
    (hE : ∀ n ∈ S, MeasurableSet (E n))
    (hz : ∀ n ∈ S, ∀ z, η₁ < ‖z - z₀‖ → ‖z - z₀‖ < η₂ → z ∉ E n → fderiv ℝ (U n) z = 0)
    (hen : ∀ n ∈ S, ∫⁻ z in E n, ‖fderiv ℝ (U n) z‖ₑ ^ 2 ≤ A * 2 ^ b n)
    (hdisj : S.PairwiseDisjoint E) :
    Summable (S.indicator fun n => ((1 : ℝ) / 2) ^ b n) := by
  classical
  set Ann : Set ℂ := {z | η₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < η₂} with hAnn
  have hnc : Continuous fun z : ℂ => ‖z - z₀‖ := by fun_prop
  have hAo : IsOpen Ann :=
    (isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)
  have hAO : Ann ⊆ O := fun z hz => hOs ‖z - z₀‖ hz (by simp)
  set c : ℝ := η₂ - η₁ with hc
  have hc0 : 0 < c := by simp [hc, h12]
  have hfin : volume Ann ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (x := z₀) (r := η₂)).ne (measure_mono ?_)
    intro z hz; simpa [dist_eq_norm] using hz.2
  -- the estimate for one function
  have hone : ∀ n ∈ S, ENNReal.ofReal c ^ 2 ≤ A * 2 ^ b n * volume (E n ∩ Ann) := by
    intro n hn
    have h1 := ofReal_sub_le_lintegral_annulus h0 hO (hU n hn) hOs (h n hn)
    have hfm : AEMeasurable (fun z => ‖fderiv ℝ (U n) z‖ₑ) (volume.restrict (E n ∩ Ann)) := by
      have hcont : ContinuousOn (fderiv ℝ (U n)) O :=
        (hU n hn).continuousOn_fderiv_of_isOpen hO le_rfl
      have := ((hcont.mono hAO).aestronglyMeasurable (μ := volume) hAo.measurableSet).eNorm
      exact this.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    have h2 : ∫⁻ z in Ann, ‖fderiv ℝ (U n) z‖ₑ = ∫⁻ z in E n ∩ Ann, ‖fderiv ℝ (U n) z‖ₑ := by
      rw [inter_comm, ← lintegral_inter_add_sdiff (fun z => ‖fderiv ℝ (U n) z‖ₑ) Ann (hE n hn)]
      have : ∫⁻ z in Ann \ E n, ‖fderiv ℝ (U n) z‖ₑ = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ => 0) (hAo.measurableSet.diff (hE n hn))]
        · simp
        · intro z hzz
          have h7 := hz n hn z hzz.1.1 hzz.1.2 hzz.2
          simp only [h7]
          rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      rw [this, add_zero]
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (E n ∩ Ann))
      Real.HolderConjugate.two_two hfm (g := 1) aemeasurable_one
    simp only [mul_one, Pi.one_apply, lintegral_const, one_pow, one_mul,
      Measure.restrict_apply_univ, ENNReal.rpow_two] at h3
    have h4 : ENNReal.ofReal c ≤ (∫⁻ z in E n ∩ Ann, ‖fderiv ℝ (U n) z‖ₑ ^ 2) ^ ((1 : ℝ) / 2) *
        volume (E n ∩ Ann) ^ ((1 : ℝ) / 2) := (h1.trans h2.le).trans h3
    calc ENNReal.ofReal c ^ 2 ≤ ((∫⁻ z in E n ∩ Ann, ‖fderiv ℝ (U n) z‖ₑ ^ 2) ^ ((1 : ℝ) / 2) *
          volume (E n ∩ Ann) ^ ((1 : ℝ) / 2)) ^ 2 := by gcongr
      _ = (∫⁻ z in E n ∩ Ann, ‖fderiv ℝ (U n) z‖ₑ ^ 2) * volume (E n ∩ Ann) := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
      _ ≤ A * 2 ^ b n * volume (E n ∩ Ann) := by
          gcongr
          exact (lintegral_mono_set inter_subset_left).trans (hen n hn)
  -- the areas are summable
  set E' : ℕ → Set ℂ := fun n => if n ∈ S then E n ∩ Ann else ∅ with hE'
  have hE'm : ∀ n, MeasurableSet (E' n) := fun n => by
    simp only [hE']; split_ifs with hn
    · exact (hE n hn).inter hAo.measurableSet
    · exact MeasurableSet.empty
  have hE'd : Pairwise (Function.onFun Disjoint E') := by
    intro i j hij
    simp only [Function.onFun, hE']
    split_ifs with hi hj
    · exact (hdisj hi hj hij).mono inter_subset_left inter_subset_left
    all_goals simp
  have hsumE : ∑' n, volume (E' n) ≠ ⊤ := by
    rw [← measure_iUnion hE'd hE'm]
    refine ne_top_of_le_ne_top hfin (measure_mono (iUnion_subset fun n => ?_))
    simp only [hE']; split_ifs
    · exact inter_subset_right
    · exact empty_subset _
  have hs1 : Summable fun n => (volume (E' n)).toReal := ENNReal.summable_toReal hsumE
  refine Summable.of_nonneg_of_le (fun n => indicator_nonneg (fun _ _ => by positivity) _)
    (fun n => ?_) (hs1.mul_left (A.toReal / c ^ 2))
  by_cases hn : n ∈ S
  · rw [indicator_of_mem hn]
    have h5 := hone n hn
    have hEn : E' n = E n ∩ Ann := by simp [hE', hn]
    have hfinE : volume (E n ∩ Ann) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (by simp)) hfinE) h5
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow] at h6
    norm_num at h6
    rw [hEn, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_div, inv_pow,
      inv_mul_le_iff₀ (by positivity)]
    linarith
  · rw [indicator_of_notMem hn]
    positivity

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## A radial potential and its second derivatives along a holomorphic function
-/

section

open Set Metric Filter Topology MeasureTheory

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {F : ℂ → ℂ}

private theorem dpos (n : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => max y 0 ^ (n + 2))
    (((n + 2 : ℕ) : ℝ) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, zero_pow (by omega : n + 1 ≠ 0), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · rw [max_self, zero_pow (by omega : n + 1 ≠ 0), mul_zero, hasDerivAt_iff_tendsto_slope]
    have h : Continuous (fun y : ℝ => max y 0 ^ (n + 1)) := by fun_prop
    have ht := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simp only [max_self, zero_pow (by omega : n + 1 ≠ 0)] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, max_self, zero_pow (by omega : n + 2 ≠ 0), sub_zero, sub_zero]
    rcases le_total 0 y with h | h
    · rw [max_eq_left h, pow_succ _ (n + 1), mul_div_cancel_right₀ _ (show y ≠ 0 from hy)]
    · simp [max_eq_right h]
  · rw [max_eq_left hx.le]
    have hh := (hasDerivAt_id' x).fun_pow (n + 2)
    rw [mul_one] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
      using congrArg (· ^ (n + 2)) (max_eq_left (le_of_lt hy))

def roof (R : ℝ) (w : ℂ) : ℝ := max (R ^ 2 - ‖w‖ ^ 2) 0

def pot (R : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℝ := roof R (F z) ^ 3

def realDot (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

def vel (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℝ := -2 * realDot (F z) (v * deriv F z)

def acc (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  -2 * (realDot (v * deriv F z) (v * deriv F z) + realDot (F z) (v * (v * deriv (deriv F) z)))

def dPot (R : ℝ) (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℝ := 3 * roof R (F z) ^ 2 * vel v F z

def ddPot (R : ℝ) (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  6 * roof R (F z) * vel v F z ^ 2 + 3 * roof R (F z) ^ 2 * acc v F z

def lapPot (R : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  12 * roof R (F z) * (2 * ‖F z‖ ^ 2 - roof R (F z)) * ‖deriv F z‖ ^ 2

private theorem line_holo (hd : Differentiable ℂ F) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => F (z + t • v)) (v * deriv F z) 0 := by
  exact (((hd z).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v :
    HasLineDerivAt ℝ F (v * deriv F z) z v)

private theorem dot_deriv {f g : ℝ → ℂ} {a b : ℂ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) : HasDerivAt (fun t => realDot (f t) (g t))
    (realDot a (g 0) + realDot (f 0) b) 0 := by
  have h1 : HasDerivAt (fun t => (f t).re) a.re 0 :=
    (Complex.reCLM.hasFDerivAt (x := f 0)).comp_hasDerivAt _ hf
  have h2 : HasDerivAt (fun t => (f t).im) a.im 0 :=
    (Complex.imCLM.hasFDerivAt (x := f 0)).comp_hasDerivAt _ hf
  have h3 : HasDerivAt (fun t => (g t).re) b.re 0 :=
    (Complex.reCLM.hasFDerivAt (x := g 0)).comp_hasDerivAt _ hg
  have h4 : HasDerivAt (fun t => (g t).im) b.im 0 :=
    (Complex.imCLM.hasFDerivAt (x := g 0)).comp_hasDerivAt _ hg
  exact ((h1.fun_mul h3).add (h2.fun_mul h4)).congr_deriv (by simp only [realDot]; ring)

private theorem line_raw (hd : Differentiable ℂ F) (R : ℝ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => R ^ 2 - ‖F (z + t • v)‖ ^ 2) (vel v F z) 0 := by
  have h := ((dot_deriv (line_holo hd z v) (line_holo hd z v)).const_sub (R ^ 2))
  simp only [zero_smul, add_zero] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, vel, realDot] at h ⊢
  exact h.congr_deriv (by ring)

private theorem line_vel (hd : Differentiable ℂ F) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => vel v F (z + t • v)) (acc v F z) 0 := by
  have h := (dot_deriv (line_holo hd z v) ((line_holo hd.deriv z v).const_mul v)).const_mul (-2)
  simp only [zero_smul, add_zero] at h
  exact h

theorem line_pot (hd : Differentiable ℂ F) (R : ℝ) (z v : ℂ) :
    HasLineDerivAt ℝ (pot R F) (dPot R v F z) z v := by
  have h := (dpos 1 _).comp (0 : ℝ) (line_raw hd R z v)
  norm_num only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceAdd] at h
  exact h

theorem line_dPot (hd : Differentiable ℂ F) (R : ℝ) (z v : ℂ) :
    HasLineDerivAt ℝ (dPot R v F) (ddPot R v F z) z v := by
  have h := (((dpos 0 _).comp (0 : ℝ) (line_raw hd R z v)).const_mul 3).fun_mul (line_vel hd z v)
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, pow_one, Nat.cast_ofNat] at h
  exact h.congr_deriv (by simp only [ddPot, roof]; ring)

theorem lapPot_eq (F : ℂ → ℂ) (R : ℝ) (z : ℂ) :
    lapPot R F z = ddPot R 1 F z + ddPot R Complex.I F z := by
  simp only [lapPot, ddPot, vel, acc, realDot, one_mul, Complex.I_mul_re, Complex.I_mul_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem continuous_pot (hd : Differentiable ℂ F) (R : ℝ) : Continuous (pot R F) := by
  have := hd.continuous
  unfold pot roof; fun_prop

theorem continuous_dPot (hd : Differentiable ℂ F) (R : ℝ) (v : ℂ) : Continuous (dPot R v F) := by
  have := hd.continuous
  have hd' := hd.deriv.continuous
  unfold dPot vel realDot roof; fun_prop

theorem continuous_ddPot (hd : Differentiable ℂ F) (R : ℝ) (v : ℂ) : Continuous (ddPot R v F) := by
  have h := hd.continuous
  have hd' := hd.deriv.continuous
  have hd'' := hd.deriv.deriv.continuous
  unfold ddPot vel acc realDot roof; fun_prop

theorem roof_eq_zero {R : ℝ} (hr : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) : roof R w = 0 :=
  max_eq_right (sub_nonpos.2 (pow_le_pow_left₀ hr.le hw 2))

theorem local_green {f f' f'' g g' g'' : ℂ → ℝ} {v : ℂ} {D : Set ℂ}
    (hf : ∀ z, HasLineDerivAt ℝ f (f' z) z v) (hf' : ∀ z, HasLineDerivAt ℝ f' (f'' z) z v)
    (hg : ∀ z ∈ D, HasLineDerivAt ℝ g (g' z) z v)
    (hg' : ∀ z ∈ D, HasLineDerivAt ℝ g' (g'' z) z v)
    (hs : tsupport f ⊆ D) (hs' : tsupport f' ⊆ D)
    (h1 : Integrable (fun z => f' z * g' z)) (h2 : Integrable (fun z => f z * g'' z))
    (h3 : Integrable (fun z => f z * g' z)) (h4 : Integrable (fun z => f'' z * g z))
    (h5 : Integrable (fun z => f' z * g z)) :
    ∫ z, f z * g'' z = ∫ z, f'' z * g z := by
  have e1 : ∫ z, f z * g'' z = -∫ z, f' z * g' z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := v) (f := f) (g := g') (f' := f') (g' := g'')
      h1 h2 h3 (fun z _ => hf z) (fun z hz => hg' z (hs hz))
  have e2 : ∫ z, f' z * g' z = -∫ z, f'' z * g z :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := v) (f := f') (g := g) (f' := f'') (g' := g')
      h4 h1 h5 (fun z _ => hf' z) (fun z hz => hg z (hs' hz))
  rw [e1, e2, neg_neg]

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Pairing a radial potential with a test function on an open set
-/

section

open Set Metric Filter Topology MeasureTheory

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {P : Set ℂ} {F : ℂ → ℂ} {s R : ℝ} {x : ℂ}

private theorem indicator_line {g g' : ℂ → ℝ} (ho : IsOpen P) (hF : Continuous F)
    {z v : ℂ} (hp : z ∈ closure P → ‖F z‖ ≤ R → z ∈ P)
    (h : HasLineDerivAt ℝ g (g' z) z v) (hg : ∀ y, R ≤ ‖F y‖ → g y = 0) :
    HasLineDerivAt ℝ (P.indicator g) (P.indicator g' z) z v := by
  by_cases hz : z ∈ P
  · rw [indicator_of_mem hz]
    exact h.congr_of_eventuallyEq (by
      filter_upwards [ho.mem_nhds hz] with y hy using indicator_of_mem hy _)
  rw [indicator_of_notMem hz]
  have h0 : HasLineDerivAt ℝ (fun _ : ℂ => (0 : ℝ)) 0 z v := hasDerivAt_const _ _
  refine h0.congr_of_eventuallyEq ?_
  by_cases hc : z ∈ closure P
  · have hlt : R < ‖F z‖ := lt_of_not_ge fun h => hz (hp hc h)
    filter_upwards [hF.norm.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    by_cases h : y ∈ P
    · rw [indicator_of_mem h]; exact hg y hy.le
    · exact indicator_of_notMem h _
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _

private theorem tsupport_of_zero {f : ℂ → ℝ} (hf : ∀ z, s ≤ ‖z - x‖ → f z = 0) :
    tsupport f ⊆ closedBall x s := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  exact le_of_not_gt fun h => hz (hf z h.le)

private theorem integrable_pair {f g : ℂ → ℝ} (ho : IsOpen P)
    (hf : Continuous f) (hg : Continuous g) (hs : ∀ z, s ≤ ‖z - x‖ → f z = 0) :
    Integrable (fun z => f z * P.indicator g z) := by
  have hk : HasCompactSupport (fun z => f z * g z) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x s)
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    by_contra! h
    exact hz (by simp [hs z h.le])
  have h1 :=
    ((hf.mul hg).integrable_of_hasCompactSupport hk (μ := volume)).indicator ho.measurableSet
  rw [show (fun z => f z * P.indicator g z) = P.indicator (f * g) from
    funext fun z => (indicator_mul_right (i := z) P f g).symm]
  exact h1

private theorem pot_test_zero (hs : 0 < s) (x z : ℂ) (hz : s ≤ ‖z - x‖) :
    pot s (fun w => w - x) z = 0 := by simp [pot, roof_eq_zero hs hz]

private theorem dPot_test_zero (hs : 0 < s) (x v z : ℂ) (hz : s ≤ ‖z - x‖) :
    dPot s v (fun w => w - x) z = 0 := by simp [dPot, roof_eq_zero hs hz]

private theorem ddPot_test_zero (hs : 0 < s) (x v z : ℂ) (hz : s ≤ ‖z - x‖) :
    ddPot s v (fun w => w - x) z = 0 := by simp [ddPot, roof_eq_zero hs hz]

private theorem green_direction (ho : IsOpen P) (hd : Differentiable ℂ F) (hs : 0 < s)
    (hR : 0 < R) (hp : ∀ z ∈ closedBall x s, z ∈ closure P → ‖F z‖ ≤ R → z ∈ P) (v : ℂ) :
    ∫ z, pot s (fun w => w - x) z * P.indicator (ddPot R v F) z =
      ∫ z, ddPot s v (fun w => w - x) z * P.indicator (pot R F) z := by
  have hG : Differentiable ℂ (fun w => w - x) := by fun_prop
  refine local_green (v := v) (D := closedBall x s)
    (f' := dPot s v (fun w => w - x)) (g' := P.indicator (dPot R v F))
    (fun z => line_pot hG s z v) (fun z => line_dPot hG s z v) ?_ ?_
    (tsupport_of_zero (pot_test_zero hs x)) (tsupport_of_zero (dPot_test_zero hs x v))
    (integrable_pair ho (continuous_dPot hG s v) (continuous_dPot hd R v) (dPot_test_zero hs x v))
    (integrable_pair ho (continuous_pot hG s) (continuous_ddPot hd R v) (pot_test_zero hs x))
    (integrable_pair ho (continuous_pot hG s) (continuous_dPot hd R v) (pot_test_zero hs x))
    (integrable_pair ho (continuous_ddPot hG s v) (continuous_pot hd R) (ddPot_test_zero hs x v))
    (integrable_pair ho (continuous_dPot hG s v) (continuous_pot hd R) (dPot_test_zero hs x v))
  · exact fun z hz => indicator_line ho hd.continuous (hp z hz) (line_pot hd R z v)
      (fun y hy => by simp [pot, roof_eq_zero hR hy])
  · exact fun z hz => indicator_line ho hd.continuous (hp z hz) (line_dPot hd R z v)
      (fun y hy => by simp [dPot, roof_eq_zero hR hy])

theorem integrable_pot_lap (ho : IsOpen P) (hd : Differentiable ℂ F) (hs : 0 < s) (R : ℝ) (x : ℂ) :
    Integrable (fun z => pot s (fun w => w - x) z * P.indicator (lapPot R F) z) := by
  have hG : Differentiable ℂ (fun w => w - x) := by fun_prop
  have hL : Continuous (lapPot R F) := by
    rw [show lapPot R F = (fun z => ddPot R 1 F z +
      ddPot R Complex.I F z) from funext (lapPot_eq _ _)]
    exact (continuous_ddPot hd R _).add (continuous_ddPot hd R _)
  exact integrable_pair ho (continuous_pot hG s) hL (pot_test_zero hs x)

theorem integrable_lap_pot (ho : IsOpen P) (hd : Differentiable ℂ F) (hs : 0 < s) (R : ℝ) (x : ℂ) :
    Integrable (fun z => lapPot s (fun w => w - x) z * P.indicator (pot R F) z) := by
  let G : ℂ → ℂ := fun w => w - x
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hL : Continuous (lapPot s G) := by
    rw [show lapPot s G = (fun z => ddPot s 1 G z +
      ddPot s Complex.I G z) from funext (lapPot_eq _ _)]
    exact (continuous_ddPot hG s _).add (continuous_ddPot hG s _)
  exact integrable_pair ho hL (continuous_pot hd R)
    (x := x) (s := s) (fun z hz => by simp [lapPot, roof_eq_zero hs hz])

theorem green_pot (ho : IsOpen P) (hd : Differentiable ℂ F) (hs : 0 < s)
    (hR : 0 < R) (hp : ∀ z ∈ closedBall x s, z ∈ closure P → ‖F z‖ ≤ R → z ∈ P) :
    ∫ z, pot s (fun w => w - x) z * P.indicator (lapPot R F) z =
      ∫ z, lapPot s (fun w => w - x) z * P.indicator (pot R F) z := by
  let G : ℂ → ℂ := fun w => w - x
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hi : ∀ v, Integrable (fun z => pot s G z * P.indicator (ddPot R v F) z) := fun v =>
    integrable_pair ho (continuous_pot hG s) (continuous_ddPot hd R v) (pot_test_zero hs x)
  have hj : ∀ v, Integrable (fun z => ddPot s v G z * P.indicator (pot R F) z) := fun v =>
    integrable_pair ho (continuous_ddPot hG s v) (continuous_pot hd R) (ddPot_test_zero hs x v)
  have he : lapPot R F = fun z => ddPot R 1 F z + ddPot R Complex.I F z := funext (lapPot_eq _ _)
  rw [he, indicator_add]
  change ∫ z, pot s G z * _ = ∫ z, lapPot s G z * _
  simp only [lapPot_eq G, mul_add, add_mul]
  rw [integral_add (hi _) (hi _), integral_add (hj _) (hj _)]
  exact congrArg₂ (· + ·) (green_direction ho hd hs hR hp 1)
    (green_direction ho hd hs hR hp Complex.I)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Area comparison between two concentric discs in the target plane
-/

section

open Set Metric Filter Topology MeasureTheory

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {P : Set ℂ} {F : ℂ → ℂ} {s r R : ℝ} {x z : ℂ}

theorem roof_nonneg (s : ℝ) (z : ℂ) : 0 ≤ roof s z := le_max_right _ _

theorem roof_le (s : ℝ) (z : ℂ) : roof s z ≤ s ^ 2 :=
  max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

theorem pot_le (s : ℝ) (F : ℂ → ℂ) (z : ℂ) : pot s F z ≤ (s ^ 2) ^ 3 :=
  pow_le_pow_left₀ (roof_nonneg _ _) (roof_le _ _) _

theorem lapPot_lb (R : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    -(12 * R ^ 4) * ‖deriv F z‖ ^ 2 ≤ lapPot R F z := by
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := roof_nonneg R (F z)
  have h2 := pow_le_pow_left₀ h1 (roof_le _ _) 2
  nlinarith [mul_nonneg h1 (sq_nonneg ‖F z‖)]

theorem lapPot_nonneg (hr : 0 < r) (h : r ≤ ‖F z‖) : 0 ≤ lapPot (3 * r / 2) F z := by
  have h1 : roof (3 * r / 2) (F z) ≤ 2 * ‖F z‖ ^ 2 :=
    max_le (by nlinarith) (by positivity)
  have h2 := roof_nonneg (3 * r / 2) (F z)
  unfold lapPot
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1)) (sq_nonneg _)

theorem lapPot_annulus (hr : 0 < r) (h : r ≤ ‖F z‖) (h' : ‖F z‖ ≤ 5 * r / 4) :
    r ^ 4 * ‖deriv F z‖ ^ 2 ≤ lapPot (3 * r / 2) F z := by
  have h1 : r ^ 2 / 2 ≤ roof (3 * r / 2) (F z) :=
    le_max_of_le_left (by nlinarith [norm_nonneg (F z)])
  have h2 : roof (3 * r / 2) (F z) ≤ 2 * ‖F z‖ ^ 2 - r ^ 2 / 2 :=
    max_le (by nlinarith) (by nlinarith)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    r ^ 4 ≤ 12 * (r ^ 2 / 2) * (r ^ 2 / 2) := by nlinarith [sq_nonneg (r ^ 2)]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith)
      (by positivity) (mul_nonneg (by norm_num) (roof_nonneg _ _))

private theorem test_bound (hs : 0 < s) (R : ℝ) (P : Set ℂ) (F : ℂ → ℂ) (x z : ℂ) :
    lapPot s (fun w => w - x) z * P.indicator (pot R F) z ≤
      (ball x s).indicator (fun _ => 24 * s ^ 4 * (R ^ 2) ^ 3) z := by
  by_cases hz : z ∈ ball x s
  swap
  · rw [indicator_of_notMem hz]
    rw [mem_ball, dist_eq_norm, not_lt] at hz
    simp [lapPot, roof_eq_zero hs hz]
  rw [indicator_of_mem hz]
  by_cases hp : z ∈ P
  swap
  · rw [indicator_of_notMem hp, mul_zero]; positivity
  rw [indicator_of_mem hp]
  have h0 := roof_nonneg s (z - x)
  have h1 := roof_nonneg R (F z)
  refine mul_le_mul ?_ (pot_le _ _ _) (by unfold pot; positivity) (by positivity)
  rw [mem_ball, dist_eq_norm] at hz
  simp only [lapPot, deriv_sub_const, deriv_id'', norm_one, one_pow, mul_one]
  have h2 := mul_le_mul (roof_le s (z - x)) (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)
    (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg (roof s (z - x))]

private def cLow (s r : ℝ) : ℝ := (s ^ 2 / 2) ^ 3 * r ^ 4
private def cHigh (s r : ℝ) : ℝ := cLow s r + (s ^ 2) ^ 3 * (12 * (3 * r / 2) ^ 4)

def zone (P : Set ℂ) (F : ℂ → ℂ) (x : ℂ) (s r : ℝ) : Set ℂ :=
  ball x s ∩ P ∩ {z | ‖F z‖ < r}

private theorem point_comparison (hs : 0 < s) (hr : 0 < r) (P : Set ℂ) (F : ℂ → ℂ) (x z : ℂ) :
    cLow s r * (zone P F x (s / 2) (5 * r / 4)).indicator (fun w => ‖deriv F w‖ ^ 2) z ≤
      cHigh s r * (zone P F x s r).indicator (fun w => ‖deriv F w‖ ^ 2) z +
        pot s (fun w => w - x) z * P.indicator (lapPot (3 * r / 2) F) z := by
  have h0 := roof_nonneg s (z - x)
  have hpot : 0 ≤ pot s (fun w => w - x) z := pow_nonneg h0 _
  have ha : 0 ≤ cLow s r := by unfold cLow; positivity
  have hb : 0 ≤ (s ^ 2) ^ 3 * (12 * (3 * r / 2) ^ 4) := by positivity
  by_cases hp : z ∈ P
  swap
  · have ho : ∀ a b, z ∉ zone P F x a b := fun _ _ hz => hp hz.1.2
    rw [indicator_of_notMem (ho _ _), indicator_of_notMem (ho _ _), indicator_of_notMem hp]
    simp
  rw [indicator_of_mem hp]
  by_cases hin : z ∈ ball x s
  swap
  · have h' : z ∉ ball x (s / 2) := fun h => hin (ball_subset_ball (by linarith) h)
    rw [indicator_of_notMem (show z ∉ zone P F x (s / 2) _ from fun h => h' h.1.1),
      indicator_of_notMem (show z ∉ zone P F x s _ from fun h => hin h.1.1)]
    rw [mem_ball, dist_eq_norm, not_lt] at hin
    simp [pot, roof_eq_zero hs hin]
  by_cases hsmall : ‖F z‖ < r
  · rw [indicator_of_mem (show z ∈ zone P F x s r from ⟨⟨hin, hp⟩, hsmall⟩)]
    have hneg : pot s (fun w => w - x) z * (-(12 * (3 * r / 2) ^ 4) * ‖deriv F z‖ ^ 2) ≤
        pot s (fun w => w - x) z * lapPot (3 * r / 2) F z :=
      mul_le_mul_of_nonneg_left (lapPot_lb _ _ _) hpot
    have hle := mul_le_mul_of_nonneg_right (pot_le s (fun w => w - x) z)
      (show 0 ≤ 12 * (3 * r / 2) ^ 4 * ‖deriv F z‖ ^ 2 by positivity)
    refine le_trans (b := cLow s r * ‖deriv F z‖ ^ 2) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => sq_nonneg _) z) ha
    · unfold cHigh; linarith
  rw [indicator_of_notMem (show z ∉ zone P F x s r from fun h => hsmall h.2), mul_zero, zero_add]
  by_cases hnew : z ∈ zone P F x (s / 2) (5 * r / 4)
  · rw [indicator_of_mem hnew]
    have hz : ‖z - x‖ < s / 2 := by simpa [mem_ball, dist_eq_norm] using hnew.1.1
    have hg : (s ^ 2 / 2) ^ 3 ≤ pot s (fun w => w - x) z :=
      pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by nlinarith [norm_nonneg (z - x)])) _
    rw [cLow, mul_assoc]
    exact mul_le_mul hg (lapPot_annulus hr (not_lt.1 hsmall) (le_of_lt hnew.2)) (by positivity) hpot
  · rw [indicator_of_notMem hnew, mul_zero]
    exact mul_nonneg hpot (lapPot_nonneg hr (not_lt.1 hsmall))

theorem zone_meas (ho : IsOpen P) (hd : Differentiable ℂ F) (x : ℂ) (s r : ℝ) :
    MeasurableSet (zone P F x s r) :=
  ((isOpen_ball.inter ho).inter (isOpen_lt hd.continuous.norm continuous_const)).measurableSet

theorem integrable_zone (hd : Differentiable ℂ F) (P : Set ℂ) (x : ℂ) (s r : ℝ) :
    IntegrableOn (fun z => ‖deriv F z‖ ^ 2) (zone P F x s r) :=
  ((hd.deriv.continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall x s)).mono_set fun _ hz => ball_subset_closedBall hz.1.1

theorem area_comparison (ho : IsOpen P) (hd : Differentiable ℂ F) (hs : 0 < s) (hr : 0 < r)
    (hp : ∀ z ∈ closedBall x s, z ∈ closure P → ‖F z‖ ≤ 3 * r / 2 → z ∈ P) :
    ((s ^ 2 / 2) ^ 3 * r ^ 4) *
      (∫ z in zone P F x (s / 2) (5 * r / 4), ‖deriv F z‖ ^ 2) ≤
      ((s ^ 2 / 2) ^ 3 * r ^ 4 + (s ^ 2) ^ 3 * (12 * (3 * r / 2) ^ 4)) *
        (∫ z in zone P F x s r, ‖deriv F z‖ ^ 2) +
      volume.real (ball x s) * (24 * s ^ 4 * ((3 * r / 2) ^ 2) ^ 3) := by
  have hi : ∀ a b, Integrable ((zone P F x a b).indicator (fun z => ‖deriv F z‖ ^ 2)) :=
    fun a b => (integrable_indicator_iff (zone_meas ho hd _ _ _)).2 (integrable_zone hd P x a b)
  have hi1 := (hi (s / 2) (5 * r / 4)).const_mul (cLow s r)
  have hi2 := (hi s r).const_mul (cHigh s r)
  have hi3 := integrable_pot_lap ho hd hs (3 * r / 2) x
  have hi4 := integrable_lap_pot ho hd hs (3 * r / 2) x
  have he := integral_mono hi1 (hi2.add hi3) (point_comparison hs hr P F x)
  simp only [Pi.add_apply] at he
  rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul,
    integral_indicator (zone_meas ho hd _ _ _), integral_indicator (zone_meas ho hd _ _ _),
    green_pot ho hd hs (by positivity) hp] at he
  refine he.trans (add_le_add le_rfl ?_)
  have hi5 : Integrable ((ball x s).indicator (fun _ => 24 * s ^ 4 * ((3 * r / 2) ^ 2) ^ 3)) :=
    (integrable_indicator_iff isOpen_ball.measurableSet).2
      (integrableOn_const measure_ball_lt_top.ne)
  have h := integral_mono hi4 hi5 (test_bound hs (3 * r / 2) P F x)
  rw [integral_indicator_const _ isOpen_ball.measurableSet, smul_eq_mul] at h
  exact h

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
