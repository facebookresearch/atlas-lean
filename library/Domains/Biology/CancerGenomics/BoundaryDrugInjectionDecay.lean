/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the drug concentration under vanishing boundary input

Testing the drug equation against the spatial constant `1` bounds the weak time derivative
of the total drug mass. Two smooth transitions localise the integrating-factor inequality
at two arbitrary times. The uniform bound on the concentration then gives decay in every
finite `Lᵖ` norm.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (surfaceMeasure lateralMeasure cylMeasure IsTrace IsH1 IsTimeTest IsContL2)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (integral_partialDeriv_eq_zero)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

variable {n : ℕ} {Ω : Set (E n)}

-- Flatten the boundary near x by a map with derivative the identity. Its local inverse
-- maps a bounded piece of the kernel of the defining differential onto a boundary patch.
private theorem finiteSurface (h : IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) := by
  obtain ⟨ρ, hρ, heq, hreg⟩ := h.exists_definingFunction
  have hz : ∀ y ∈ frontier Ω, ρ y = 0 := by
    rw [heq]
    exact frontier_lt_subset_eq hρ.continuous continuous_const
  constructor
  rw [surfaceMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have hc := h.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  apply hc.measure_lt_top_of_nhdsWithin
  intro x hx
  let L := fderiv ℝ ρ x
  have hn : L.toLinearMap ≠ 0 := fun e => hreg x (hz x hx)
    (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
  obtain ⟨u, hu⟩ :=
    surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (by simp) hn 1
  change L u = 1 at hu
  let P := LinearMap.ker L.toLinearMap
  have hdim : (Module.finrank ℝ P : ℝ) = n - 1 := by
    have hd : Module.finrank ℝ P + 1 = n := by
      simpa [E, P] using Module.Dual.finrank_ker_add_one_of_ne_zero hn
    exact eq_sub_of_add_eq (by exact_mod_cast hd)
  let F := fun y => y + (ρ y - L y) • u
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (E n) : E n →L[ℝ] E n) x := by
    have hd : HasStrictFDerivAt ρ L x := hρ.hasStrictFDerivAt (by simp)
    have h0 := (hasStrictFDerivAt_id (𝕜 := ℝ) x).add ((hd.sub L.hasStrictFDerivAt).smul_const u)
    rw [sub_self, ContinuousLinearMap.zero_smulRight, add_zero] at h0
    exact h0
  obtain ⟨K, s, hs, hK⟩ := hF.to_localInverse.exists_lipschitzOnWith
  let r := ‖F x‖ + 1
  let B := Subtype.val '' (Metric.closedBall (0 : P) r)
  have hb : Measure.hausdorffMeasure ((n : ℝ) - 1) B < ⊤ := by
    have hi : Isometry (Subtype.val : P → E n) := fun _ _ => rfl
    unfold B
    rw [← hdim, hi.hausdorffMeasure_image (.inl (by positivity))]
    exact (isCompact_closedBall _ _).measure_lt_top
  refine ⟨_, ?_, lt_of_le_of_lt ((hK.mono (inter_subset_left (t := B))).hausdorffMeasure_image_le
    (show 0 ≤ (n : ℝ) - 1 by rw [← hdim]; positivity))
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by rw [← hdim]; positivity)
        ENNReal.coe_ne_top) ((measure_mono inter_subset_right).trans_lt hb))⟩
  have hf := hF.hasFDerivAt.continuousAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hF.eventually_left_inverse,
    mem_nhdsWithin_of_mem_nhds (hf hs), mem_nhdsWithin_of_mem_nhds
      (hf.norm.eventually (gt_mem_nhds (show ‖F x‖ < r by dsimp [r]; linarith)))]
    with y hy he hys hyr
  refine ⟨F y, ⟨hys, ?_⟩, he⟩
  have hyp : F y ∈ P := by
    change L (F y) = 0
    simp [F, hu, hz y hy]
  exact ⟨⟨F y, hyp⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hyr, rfl⟩

private theorem unitTrace (h : IsSmoothBoundedDomain Ω) (ho : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure (surfaceMeasure Ω)] :
    IsH1 Ω (fun _ => 1) (fun _ _ => 0) ∧ IsTrace Ω (fun _ => 1) (fun _ _ => 0) (fun _ => 1) := by
  obtain ⟨r, hr⟩ := h.isBounded.closure.subset_ball 0
  obtain ⟨a, ha⟩ := h.isConnected.nonempty
  have hp := dist_nonneg.trans_lt (Metric.mem_ball.mp (hr (subset_closure ha)))
  let b : ContDiffBump (0 : E n) := ⟨r, r + 1, hp, by linarith⟩
  have hone : ∀ x ∈ closure Ω, (⇑b) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    fun _ hx => b.eventuallyEq_one_of_mem_ball (hr hx)
  have hv : ∀ᵐ x ∂volume.restrict Ω, b x = 1 :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => (hone x (subset_closure hx)).eq_of_nhds
  have hs : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ frontier Ω :=
    Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _
  refine ⟨⟨memLp_const _, fun i => ⟨MemLp.zero', ?_⟩⟩, memLp_const _, fun _ => b,
    fun _ => ⟨b.contDiff, b.hasCompactSupport⟩, ?_, fun i => ?_, ?_⟩
  · intro ψ hψ
    simp [integral_partialDeriv_eq_zero hψ i]
  · apply tendsto_const_nhds.congr' (Eventually.of_forall fun _ => ?_)
    rw [eLpNorm_congr_ae (g := 0) ?_, eLpNorm_zero]
    filter_upwards [hv] with x hx using sub_eq_zero.mpr hx
  · apply tendsto_const_nhds.congr' (Eventually.of_forall fun _ => ?_)
    rw [eLpNorm_congr_ae (g := 0) ?_, eLpNorm_zero]
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simp [partialDeriv, (hone x (subset_closure hx)).fderiv_eq]
  · apply tendsto_const_nhds.congr' (Eventually.of_forall fun _ => ?_)
    rw [eLpNorm_congr_ae (g := 0) ?_, eLpNorm_zero]
    filter_upwards [hs] with x hx
    exact sub_eq_zero.mpr (hone x (frontier_subset_closure hx)).eq_of_nhds

private theorem massContinuous {τ : ℝ} {U : ℝ → E n → ℝ} [IsFiniteMeasure (volume.restrict Ω)]
    (h : IsContL2 τ Ω U) : ContinuousOn (fun t => ∫ x in Ω, U t x) (Icc 0 τ) := by
  intro s hs
  let μ := volume.restrict Ω
  refine tendsto_integral_of_L1' (μ := μ) (F := U) (U s)
    (eventually_mem_nhdsWithin.mono fun t ht => (h.1 t ht).integrable (by norm_num)) ?_
  have hf : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ univ)).ne
  have ht := ENNReal.Tendsto.mul_const (h.2 s hs) (.inr hf)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
    ((h.1 t ht').sub (h.1 s hs)).aestronglyMeasurable

-- Compare the p-th moment with the mass, also for the endpoint p = 1.
private theorem lpOfMass {U : ℝ → E n → ℝ} {C : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hi : ∀ t, 0 ≤ t → Integrable (U t) (volume.restrict Ω))
    (hb : ∀ t, 0 ≤ t → ∀ᵐ x ∂volume.restrict Ω, U t x ∈ Icc 0 C)
    (hm : Tendsto (fun t => ∫ x in Ω, U t x) atTop (𝓝 0)) :
    Tendsto (fun t => eLpNorm (U t) p (volume.restrict Ω)) atTop (𝓝 0) := by
  have hp0 := one_pos.trans_le hp
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq' : 0 < 1 / p.toReal := one_div_pos.mpr (one_pos.trans_le hq)
  have hf := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hq) (ENNReal.ofReal_ne_top (r := C))
  have ht := (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hm) (.inr hf.ne)).ennrpow_const
    (1 / p.toReal)
  rw [ENNReal.ofReal_zero, mul_zero, ENNReal.zero_rpow_of_pos hq'] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hpt (hi t ht').aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hi t ht') ((hb t ht').mono fun _ hx => hx.1),
    ← lintegral_const_mul' _ _ hf.ne]
  apply ENNReal.rpow_le_rpow _ hq'.le
  apply lintegral_mono_ae
  filter_upwards [hb t ht'] with x hx
  rw [Real.eNorm_eq_ofReal hx.1]
  calc
    _ = ENNReal.ofReal (U t x) ^ (p.toReal - 1) * ENNReal.ofReal (U t x) := by
      simpa using (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (U t x)) _ 1
        (sub_nonneg.mpr hq) zero_le_one)
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2)
      (sub_nonneg.mpr hq)) bot_le

private theorem stepUp {a b : ℝ} (h : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Monotone f ∧ (∀ t ≤ a, f t = 0) ∧
      (∀ t ≥ b, f t = 1) ∧ ∀ t, deriv f t ≠ 0 → t ∈ Icc a b := by
  have hp := sub_pos.mpr h
  let f := fun t => Real.smoothTransition ((t - a) / (b - a))
  have hz : ∀ t ≤ a, f t = 0 := fun _ ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le)
  have ho : ∀ t ≥ b, f t = 1 := fun _ ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hp).mpr (sub_le_sub_right ht a))
  refine ⟨f, Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun _ _ hle => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hle a) hp.le), hz, ho, ?_⟩
  intro t ht
  constructor
  · by_contra! hta
    have he : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (gt_mem_nhds hta).mono fun _ hy => hz _ (le_of_lt hy)
    exact ht (by rw [he.deriv_eq, deriv_const])
  · by_contra! hbt
    have he : f =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (lt_mem_nhds hbt).mono fun _ hy => ho _ (le_of_lt hy)
    exact ht (by rw [he.deriv_eq, deriv_const])

private theorem stepIntegral {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ t in Ioo 0 τ, deriv f t) = f τ - f 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => hf.differentiable (by simp) _)
    ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)

-- If the weighted mass increased, localise the rising and falling edges of the test
-- where its values are separated. Each edge has derivative of integral one before subtraction.
private theorem weakAntitone {m : ℝ → ℝ} {k q a b τ : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < τ) (hm : ContinuousOn m (Icc 0 τ))
    (hw : ∀ θ : ℝ → ℝ, IsTimeTest τ θ → (∀ t, 0 ≤ θ t) → (∀ t < a, θ t = 0) →
      (∫ t in Ioo 0 τ, (k * θ t - deriv θ t) * m t) ≤ k * q * ∫ t in Ioo 0 τ, θ t) :
    Real.exp (k * b) * (m b - q) ≤ Real.exp (k * a) * (m a - q) := by
  let w := fun t => Real.exp (k * t) * (m t - q)
  have hc : ContinuousOn w (Icc 0 τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn.mul
      (hm.sub continuousOn_const)
  by_contra! h
  obtain ⟨r, har, hrb⟩ := exists_between (show w a < w b from h)
  obtain ⟨s, hrs, hsb⟩ := exists_between hrb
  have hca := hc.continuousAt (Icc_mem_nhds ha (hab.trans hb))
  have hcb := hc.continuousAt (Icc_mem_nhds (ha.trans hab) hb)
  obtain ⟨c, hac, hc'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (gt_mem_nhds hab) (hca (gt_mem_nhds har))))
  obtain ⟨d, hbd, hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (gt_mem_nhds hb) (hcb (lt_mem_nhds hsb))))
  have hcb' : c < b := (hc' (right_mem_Icc.mpr hac.le)).1
  have hdτ : d < τ := (hd' (right_mem_Icc.mpr hbd.le)).1
  obtain ⟨f, hf, hfm, hf0, hf1, hdf⟩ := stepUp hac
  obtain ⟨g, hg, hgm, hg0, hg1, hdg⟩ := stepUp hbd
  let θ := fun t => Real.exp (k * t) * (f t - g t)
  have ht : ContDiff ℝ ∞ θ := by
    exact (contDiff_const.mul contDiff_id).exp.mul (hf.sub hg)
  have h0 : ∀ t ≤ a, θ t = 0 := fun t hta => by
    simp [θ, hf0 t hta, hg0 t (hta.trans hab.le)]
  have hs : tsupport θ ⊆ Icc a d := by
    apply closure_minimal _ isClosed_Icc
    intro t hne
    constructor
    · exact le_of_not_ge fun hta => hne (h0 t hta)
    · exact le_of_not_ge fun hdt => hne (by
        simp [θ, hf1 t ((hcb'.trans hbd).le.trans hdt), hg1 t hdt])
  have hn : ∀ t, 0 ≤ θ t := by
    intro t
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    rcases le_total t b with htb | hbt
    · rw [hg0 _ htb, ← hf0 (min a t) (min_le_left _ _)]
      exact hfm (min_le_right _ _)
    · rw [hf1 t (hcb'.le.trans hbt), ← hg1 d le_rfl]
      rcases le_total t d with htd | hdt
      · exact hgm htd
      · rw [hg1 t hdt, hg1 d le_rfl]
  have hτ := ha.trans (hab.trans hb)
  have hθ := hw θ ⟨ht, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Icc_subset_Ioo ha hdτ)⟩ hn (fun t hta => h0 t hta.le)
  let F := fun t => k * q * θ t - q * deriv θ t + s * deriv g t - r * deriv f t
  have hF : ∀ t, F t ≤ (k * θ t - deriv θ t) * m t := by
    intro t
    have ht' : deriv θ t = Real.exp (k * t) * k * (f t - g t) +
        Real.exp (k * t) * (deriv f t - deriv g t) := by
      have he := ((hasDerivAt_id' t).const_mul k).exp
      simpa [θ] using! (he.mul (((hf.differentiable (by simp)) t).hasDerivAt.sub
        ((hg.differentiable (by simp)) t).hasDerivAt)).deriv
    have hfr : w t * deriv f t ≤ r * deriv f t := by
      by_cases he : deriv f t = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hc' (hdf t he)).2) hfm.deriv_nonneg
    have hgs : s * deriv g t ≤ w t * deriv g t := by
      by_cases he : deriv g t = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hd' (hdg t he)).2) hgm.deriv_nonneg
    unfold F
    rw [ht']
    dsimp [θ, w] at *
    linarith only [hfr, hgs]
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u (Ioo 0 τ) :=
    hu.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have i₁ := (hi ht.continuous).const_mul (k * q)
  have i₂ := (hi (ht.continuous_deriv (by simp))).const_mul q
  have i₃ := (hi (hg.continuous_deriv (by simp))).const_mul s
  have i₄ := (hi (hf.continuous_deriv (by simp))).const_mul r
  have hle := (integral_mono (((i₁.sub i₂).add i₃).sub i₄)
    (((continuous_const.mul ht.continuous).sub (ht.continuous_deriv (by simp))).continuousOn.mul
      hm |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hF).trans hθ
  rw [integral_sub' ((i₁.sub i₂).add i₃) i₄, integral_add' (i₁.sub i₂) i₃, integral_sub' i₁ i₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    stepIntegral hτ ht, stepIntegral hτ hg, stepIntegral hτ hf, hf0 0 ha.le,
    hg0 0 (ha.trans hab).le, hf1 τ (hcb'.trans hb).le, hg1 τ hdτ.le,
    h0 0 ha.le, show θ τ = 0 by simp [θ, hf1 τ (hcb'.trans hb).le, hg1 τ hdτ.le]] at hle
  linarith

-- Slice-wise nonnegativity is given for every time. Use a measurable representative of
-- the state vector to transfer it to the product measure, without changing the solution.
private theorem positiveDensities {τ : ℝ} {X : State n}
    (hw : AEMeasurable (fun z => X.densities z.1 z.2) (cylMeasure τ Ω))
    (hp : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, ∀ j, 0 ≤ X.densities t x j) :
    ∀ᵐ z ∂cylMeasure τ Ω, 0 ≤ X.densities z.1 z.2 := by
  rw [cylMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict] at hw ⊢
  have hm : ∀ᵐ z ∂(volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω),
      hw.mk _ z ∈ Ici (0 : Fin 4 → ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae (hw.measurable_mk measurableSet_Ici)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod hw.ae_eq_mk]
      with t ht he
    filter_upwards [he, hp t (Ioo_subset_Icc_self ht)] with x hx hp'
    rw [← hx]
    exact hp'
  filter_upwards [hm, hw.ae_eq_mk] with z hz he
  exact he.symm ▸ (show 0 ≤ hw.mk _ z from hz)

private theorem massTest {M : Model n} {δ₀ r₀ R₀ k₀ τ A ε a : ℝ} {v : ℝ → E n → ℝ}
    {X : State n} (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (ho : IsOpen M.Ω)
    [IsFiniteMeasure (volume.restrict M.Ω)] [IsFiniteMeasure (surfaceMeasure M.Ω)]
    (hv : M.InputBound v τ A) (hX : M.IsWeakSolution v τ X)
    (hε : ∀ᵐ z ∂lateralMeasure τ M.Ω, a ≤ z.1 → |v z.1 z.2| ≤ ε)
    (θ : ℝ → ℝ) (ht : IsTimeTest τ θ) (hn : ∀ t, 0 ≤ θ t) (hz : ∀ t < a, θ t = 0) :
    (∫ t in Ioo 0 τ, (k₀ * θ t - deriv θ t) * ∫ x in M.Ω, X.U t x) ≤
      (surfaceMeasure M.Ω).real univ * ε * ∫ t in Ioo 0 τ, θ t := by
  let μ := volume.restrict M.Ω
  let ν := volume.restrict (Ioo 0 τ)
  have hprod : cylMeasure τ M.Ω = ν.prod μ := by
    rw [cylMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have : IsFiniteMeasure (cylMeasure τ M.Ω) := by rw [hprod]; infer_instance
  obtain ⟨hp, _, _, hN, hT, hI, hU⟩ := hX
  let w := fun z : ℝ × E n => X.densities z.1 z.2
  let k := fun z : ℝ × E n => M.k₂ z.1 z.2 (w z)
  let u := Function.uncurry X.U
  have hw : AEMeasurable w (cylMeasure τ M.Ω) := by
    apply AEMeasurable.of_eval
    intro i
    fin_cases i
    · exact hN.1.1.aemeasurable
    · exact hT.1.1.aemeasurable
    · exact hI.1.1.aemeasurable
    · exact hU.1.1.aemeasurable
  have hk : AEMeasurable k (cylMeasure τ M.Ω) := hM.k₂_measurable.comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hw))
  obtain ⟨K, hK⟩ := hM.k₂_bounds.2 τ
  have hmem : ∀ᵐ z ∂cylMeasure τ M.Ω, z ∈ Ioo 0 τ ×ˢ M.Ω :=
    ae_restrict_mem (measurableSet_Ioo.prod ho.measurableSet)
  have hb : ∀ᵐ z ∂cylMeasure τ M.Ω, k z ∈ Icc k₀ K ∧ 0 ≤ u z := by
    filter_upwards [positiveDensities hw hp, hmem] with z hpos hm
    exact ⟨hK _ (Ioo_subset_Icc_self hm.1) _ hm.2 _ hpos, hpos 3⟩
  have hu : Integrable u (cylMeasure τ M.Ω) := hU.1.1.integrable (by norm_num)
  have hku : Integrable (fun z => k z * u z) (cylMeasure τ M.Ω) := by
    apply hu.bdd_mul (c := K) hk.aestronglyMeasurable
    filter_upwards [hb] with z h
    rw [Real.norm_eq_abs, abs_of_nonneg (hM.k₂_bounds.1.le.trans h.1.1)]
    exact h.1.2
  have hmul {g : ℝ × E n → ℝ} (hg : Integrable g (cylMeasure τ M.Ω))
      {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun z => f z.1 * g z) (cylMeasure τ M.Ω) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 τ) hf.continuousOn
    exact hg.bdd_mul (c := B) (hf.measurable.comp measurable_fst).aestronglyMeasurable
      (hmem.mono fun _ hm => hB _ (Ioo_subset_Icc_self hm.1))
  have hd := ht.1.continuous_deriv (by simp)
  let f := fun t => k₀ * θ t - deriv θ t
  have hf := hmul hu ((continuous_const.mul ht.1.continuous).sub hd) (f := f)
  have hleft : (∫ z, f z.1 * u z ∂cylMeasure τ M.Ω) =
      ∫ t in Ioo 0 τ, f t * ∫ x in M.Ω, X.U t x := by
    rw [hprod] at hf ⊢
    rw [integral_prod _ hf]
    simp only [u, μ, ν, Function.uncurry_apply_pair, integral_const_mul]
  obtain ⟨h1, htr⟩ := unitTrace hM.domain ho
  have he := hU.2.2.2 θ ht _ _ _ h1 htr
  change (∫ z, (-(deriv θ z.1 * u z * 1) + θ z.1 *
      (M.d 3 z.1 z.2 (u z) * ∑ i, X.DU i z.1 z.2 * 0 - -(k z * u z) * 1)) ∂cylMeasure τ M.Ω) =
      _ at he
  simp only [mul_one, mul_zero, Finset.sum_const_zero, zero_sub, neg_neg] at he
  rw [← hleft]
  calc
    _ ≤ ∫ z, (-(deriv θ z.1 * u z) + θ z.1 * (k z * u z)) ∂cylMeasure τ M.Ω := by
      apply integral_mono_ae hf ((hmul hu hd).neg.add (hmul hku ht.1.continuous))
      filter_upwards [hb] with z h
      change f z.1 * u z ≤ -(deriv θ z.1 * u z) + θ z.1 * (k z * u z)
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.1.1 h.2) (hn z.1)]
    _ = _ := he
    _ ≤ ∫ z, ε * θ z.1 ∂lateralMeasure τ M.Ω := by
      have hi : Integrable θ ν := ht.1.continuous.continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
      refine integral_mono_of_nonneg ?_ ((hi.const_mul ε).comp_fst (surfaceMeasure M.Ω)) ?_
      · filter_upwards [hv.2.2.1] with z hvz
        exact mul_nonneg (hn z.1) (mul_nonneg hvz (hM.heaviside.mem_Icc _).1)
      filter_upwards [hv.2.2.1, hε] with z hvz hez
      rcases lt_or_ge z.1 a with h | h
      · simp [hz _ h]
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hvz
        (hM.heaviside.mem_Icc _).2).trans ((le_abs_self _).trans (hez h))) (hn z.1)
    _ = _ := by
      rw [lateralMeasure, integral_fun_fst (fun t => ε * θ t), smul_eq_mul, integral_const_mul,
        mul_assoc]

/-- **Decay of the drug concentration** (Morgan, Tang and Yin, Lemma 2.6) (not read; unverified).
Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the
immune source satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`,
and let `‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`). Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`), and let `1 ≤ p < ∞`. Then `‖U(t)‖_{L^p(Ω)} → 0` as `t → ∞`.

The decay assumption concerns only `v`; the uniform bound on the solution is a hypothesis.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Lemma 2.6
and (H5) (not read; unverified). -/
public theorem tendsto_eLpNorm_drug {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) :
    Tendsto (fun t => eLpNorm (X.U t) p (volume.restrict M.Ω)) atTop (𝓝 0) := by
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, he, _⟩ := hM.domain.exists_definingFunction
    rw [he]
    exact isOpen_lt hρ.continuous continuous_const
  have : IsFiniteMeasure (volume.restrict M.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hM.domain.isBounded.measure_lt_top⟩
  have : IsFiniteMeasure (surfaceMeasure M.Ω) := finiteSurface hM.domain
  have hc : ∀ τ, 0 < τ → IsContL2 τ M.Ω X.U :=
    fun τ hτ => (hX τ hτ).2.2.2.2.2.2.2.1
  have hu : ∀ t, 0 ≤ t → ∀ᵐ x ∂volume.restrict M.Ω, 0 ≤ X.U t x := by
    intro t ht
    filter_upwards [(hX (t + 1) (by linarith)).1 t ⟨ht, by linarith⟩] with x hx using hx 3
  refine lpOfMass (C := C) hp hpt (fun t ht =>
    ((hc (t + 1) (by linarith)).1 t ⟨ht, by linarith⟩).integrable (by norm_num)) ?_ ?_
  · intro t ht
    filter_upwards [hu t ht, hC t ht] with x hx hy using ⟨hx, hy 3⟩
  let m := fun t => ∫ x in M.Ω, X.U t x
  have hk := hM.k₂_bounds.1
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun δ hδ => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact hr.trans_le (integral_nonneg_of_ae (hu t ht))
  let S := (surfaceMeasure M.Ω).real univ
  have hS : 0 ≤ S := measureReal_nonneg
  let ε := δ * k₀ / (S + 1)
  have he : 0 < ε := by unfold ε; positivity
  let q := S * ε / k₀
  have hq : q < δ := by
    rw [show q = S * (δ * k₀ / (S + 1)) / k₀ from rfl, div_lt_iff₀ hk, ← mul_div_assoc,
      div_lt_iff₀ (show 0 < S + 1 by positivity)]
    nlinarith only [mul_pos hδ hk]
  obtain ⟨T, hT⟩ := hvan ε he
  let a := max T 1
  have ha : 0 < a := one_pos.trans_le (le_max_right _ _)
  let B := Real.exp (k₀ * a) * (m a - q)
  have ht : Tendsto (fun t : ℝ => Real.exp (-(k₀ * t)) * B + q) atTop (𝓝 q) := by
    have hl : Tendsto (fun t : ℝ => Real.exp (-(k₀ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa using (hl.mul_const B).add_const q
  filter_upwards [eventually_gt_atTop a, ht.eventually (gt_mem_nhds hq)] with b hab hb
  have hτ : 0 < b + 1 := by linarith
  have hle : Real.exp (k₀ * b) * (m b - q) ≤ B := by
    refine weakAntitone ha hab (lt_add_one b) (massContinuous (hc _ hτ)) ?_
    intro θ hθ hn hz
    rw [show k₀ * q = S * ε by unfold q; field_simp]
    apply massTest hM ho (hv _ hτ) (hX _ hτ) _ θ hθ hn hz
    filter_upwards [hT (b + 1)] with z hz' using fun hz'' => hz' ((le_max_left T 1).trans hz'')
  refine lt_of_le_of_lt ?_ (show Real.exp (-(k₀ * b)) * B + q < δ from hb)
  rw [← sub_le_iff_le_add, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  exact hle

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
