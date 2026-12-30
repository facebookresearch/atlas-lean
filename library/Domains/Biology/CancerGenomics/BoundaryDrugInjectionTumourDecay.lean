/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Domains.Biology.CancerGenomics.BoundaryDrugInjectionDecay
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import MathlibExt.Probability.Distributions.GaussianL2Limit

/-!
# Exponential decay of the tumour density

In the chemotherapy model of `Domains.Biology.CancerGenomics.BoundaryDrugInjection` with vanishing
injection, the tumour density of a global weak solution bounded uniformly in time decays
exponentially in `L^∞(Ω)` when the immune density is eventually at least `γ` and `R₀ < c₂ γ`
(`tumour_exponential_decay`). `weak_comparison` is a comparison principle for affine functions
`α(t) u + β(t)` of a weak solution `u` of a linear equation with zero flux.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (surfaceMeasure lateralMeasure cylMeasure IsTrace IsH1 IsTimeTest IsL2H1 IsContL2)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (integral_partialDeriv_eq_zero)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

variable {n : ℕ} {Ω : Set (E n)}

local notation "S" => Real.smoothTransition

/-! ### Averages of translations in `L²` -/

private theorem sq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

-- translation is continuous in `L²`
private theorem tendsto_translate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}
    [m.IsAddHaarMeasure] {f : X → ℝ} (hf : MemLp f 2 m) :
    Tendsto (fun y => eLpNorm (fun x => f (x - y) - f x) 2 m) (𝓝 0) (𝓝 0) := by
  let T : C(X × X, X) := ⟨fun z => z.2 - z.1, continuous_snd.sub continuous_fst⟩
  have hT (y : X) : MeasurePreserving (T.curry y) m m := measurePreserving_sub_right m y
  have hc := (continuous_const : Continuous fun _ : X => hf.toLp f).compMeasurePreservingLp
    T.curry.continuous hT (by norm_num)
  have ht := (hc.tendsto 0).edist (tendsto_const_nhds (x := hf.toLp f))
  have he (y : X) : edist (Lp.compMeasurePreserving (T.curry y) (hT y) (hf.toLp f)) (hf.toLp f) =
      eLpNorm (fun x => f (x - y) - f x) 2 m := by
    rw [Lp.toLp_compMeasurePreserving, Lp.edist_toLp_toLp]
    rfl
  simp only [he] at ht
  simpa using ht

-- averages of `f` over translations by vectors of norm at most `r k → 0` converge to `f`
private theorem tendsto_average {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    {m : Measure X} [m.IsAddHaarMeasure] {f : X → ℝ} (hf : MemLp f 2 m) {P : ℕ → Measure Y}
    [∀ k, IsProbabilityMeasure (P k)] {T : ℕ → Y → X} (hT : ∀ k, Measurable (T k)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hP : ∀ k, ∀ᵐ y ∂P k, ‖T k y‖ ≤ r k) :
    Tendsto (fun k => eLpNorm (fun x => (∫ y, f (x - T k y) ∂P k) - f x) 2 m) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((ENNReal.tendsto_nhds_zero.mp (tendsto_translate hf)) ε hε)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with k hk
  have hq : QuasiMeasurePreserving (fun p : X × Y => p.1 - T k p.2) (m.prod (P k)) m :=
    .prod_of_left (measurable_fst.sub ((hT k).comp measurable_snd)).aemeasurable
      (ae_of_all _ fun y => (measurePreserving_sub_right m (T k y)).quasiMeasurePreserving)
  have hs : AEStronglyMeasurable (fun p : X × Y => f (p.1 - T k p.2)) (m.prod (P k)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hj : AEStronglyMeasurable (fun p : X × Y => f (p.1 - T k p.2) - f p.1) (m.prod (P k)) :=
    hs.sub hf.aestronglyMeasurable.comp_fst
  have hF : AEStronglyMeasurable (fun x => (∫ y, f (x - T k y) ∂P k) - f x) m :=
    hs.integral_prod_right'.sub hf.aestronglyMeasurable
  have hsw : (∫⁻ x, ∫⁻ y, ‖f (x - T k y) - f x‖ₑ ^ 2 ∂P k ∂m) =
      ∫⁻ y, ∫⁻ x, ‖f (x - T k y) - f x‖ₑ ^ 2 ∂m ∂P k :=
    lintegral_lintegral_swap (hj.eNorm.pow_const 2)
  have hle : (∫⁻ x, ∫⁻ y, ‖f (x - T k y) - f x‖ₑ ^ 2 ∂P k ∂m) ≤ ε ^ 2 := by
    rw [hsw]
    refine (lintegral_mono_ae ?_).trans (by simp : (∫⁻ _, ε ^ 2 ∂P k) ≤ ε ^ 2)
    filter_upwards [hP k] with y hy
    rw [← sq_eLpNorm]
    · gcongr
      exact hball (by simpa using hy.trans_lt hk)
    · exact ((hf.comp_measurePreserving (measurePreserving_sub_right m (T k y))).sub hf
        ).aestronglyMeasurable
  have hsq : eLpNorm (fun x => (∫ y, f (x - T k y) ∂P k) - f x) 2 m ^ 2 ≤ ε ^ 2 := by
    rw [sq_eLpNorm hF]
    refine (lintegral_mono_ae ?_).trans hle
    filter_upwards [hj.prodMk_left] with x hx
    rw [← sq_eLpNorm hx]
    by_cases hG : MemLp (fun y => f (x - T k y) - f x) 2 (P k)
    · have hi := hG.integrable (by norm_num)
      have he : (∫ y, f (x - T k y) ∂P k) - f x = ∫ y, (f (x - T k y) - f x) ∂P k := by
        have h := integral_add hi (integrable_const (f x))
        simp only [sub_add_cancel, integral_const, probReal_univ, one_smul] at h
        rw [h, add_sub_cancel_right]
      rw [he]
      gcongr
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm hx]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    · rw [not_lt_top_iff.mp (show ¬ eLpNorm (fun y => f (x - T k y) - f x) 2 (P k) < ⊤ from hG)]
      simp
  exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp hsq

/-! ### Smooth functions and `H¹(Ω)` on a smooth bounded domain -/

private theorem smoothDomain_isOpen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Ω : Set V} (h : IsSmoothBoundedDomain Ω) : IsOpen Ω :=
  let ⟨_, hρ, hΩ, _⟩ := h.exists_definingFunction
  hΩ ▸ isOpen_lt hρ.continuous continuous_const

private theorem isFiniteMeasure_domain (h : IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact h.isBounded.measure_lt_top⟩

-- near a point of `closure Ω`, small moves in the directions of a fixed ball lead into `Ω`
private theorem inward {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Set V}
    (h : IsSmoothBoundedDomain Ω) {x₀ : V} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (ν : V) (δ : ℝ) (U : Set V), 0 < δ ∧ IsOpen U ∧ x₀ ∈ U ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x ∈ U, x ∈ closure Ω → ∀ z ∈ Metric.closedBall ν δ, x + ε • z ∈ Ω := by
  obtain ⟨ρ, hρ, hΩ, hreg⟩ := h.exists_definingFunction
  have hcl : ∀ x ∈ closure Ω, ρ x ≤ 0 :=
    closure_minimal (fun x hx => (show ρ x < 0 by rwa [hΩ] at hx).le)
      (isClosed_le hρ.continuous continuous_const)
  let L := fderiv ℝ ρ x₀
  -- `ρ (x + ε z) ≤ (1 - ε) ρ x + ε (ρ x + L z + c ‖z‖)` for `x` near `x₀` and small `ε`
  obtain ⟨ν, hν⟩ : ∃ ν : V, ρ x₀ + L ν < 0 := by
    rcases (hcl x₀ hx₀).lt_or_eq with hlt | heq
    · exact ⟨0, by simpa using hlt⟩
    · obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
        by_contra! hz
        exact hreg x₀ heq (ContinuousLinearMap.ext hz)
      exact ⟨-(L u)⁻¹ • u, by simp [heq, hu]⟩
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ ρ x₀ + L ν + c * ‖ν‖ < 0 := by
    have hcont : ContinuousAt (fun c : ℝ => ρ x₀ + L ν + c * ‖ν‖) 0 := by fun_prop
    have hlt : ∀ᶠ c : ℝ in 𝓝[>] 0, ρ x₀ + L ν + c * ‖ν‖ < 0 :=
      nhdsWithin_le_nhds (hcont.eventually_lt_const (by simpa using hν))
    exact (eventually_mem_nhdsWithin.and hlt).exists
  have hopen : IsOpen {p : V × V | ρ p.1 + L p.2 + c * ‖p.2‖ < 0} :=
    isOpen_lt ((hρ.continuous.comp continuous_fst).add (L.continuous.comp continuous_snd) |>.add
      (continuous_const.mul continuous_snd.norm)) continuous_const
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hopen (x₀, ν) hc'
  have hstrict : HasStrictFDerivAt ρ L x₀ := hρ.hasStrictFDerivAt (by simp)
  obtain ⟨r, hr, hle⟩ := Metric.eventually_nhds_iff.mp (hstrict.isLittleO.def hc)
  refine ⟨ν, s / 2, Metric.ball x₀ (min s (r / 2)), half_pos hs, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hs (half_pos hr)), ?_⟩
  have hN : 0 < ‖ν‖ + s := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos (half_pos hr) hN))]
    with ε hε x hx hxΩ z hz
  have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hεr : ε * (‖ν‖ + s) < r / 2 := (lt_div_iff₀ hN).mp (hε.2.trans_le (min_le_right _ _))
  have hx' : dist x x₀ < min s (r / 2) := hx
  have hzs : dist z ν ≤ s / 2 := hz
  have hzn : ‖z‖ ≤ ‖ν‖ + s := by
    have := norm_sub_norm_le z ν
    rw [← dist_eq_norm] at this
    linarith
  have h1 := hball (show (x, z) ∈ Metric.ball (x₀, ν) s by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hx'.trans_le (min_le_left _ _)) (by linarith))
  have h2 := @hle (x + ε • z, x) (by
    rw [Prod.dist_eq]
    refine max_lt ?_ ((hx'.trans_le (min_le_right _ _)).trans (half_lt_self hr))
    calc dist (x + ε • z) x₀ ≤ dist (x + ε • z) x + dist x x₀ := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by
        refine add_lt_add ?_ (hx'.trans_le (min_le_right _ _))
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left hzn hε.1.le).trans_lt hεr
      _ = r := add_halves r)
  have h3 := hcl x hxΩ
  simp only [mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hε.1.le] at h1 h2
  rw [hΩ]
  change ρ (x + ε • z) < 0
  have h4 := (le_abs_self _).trans h2
  nlinarith [mul_pos hε.1 (neg_pos.mpr h1), mul_nonneg (sub_nonneg.mpr hε1.le) (neg_nonneg.mpr h3)]

private noncomputable abbrev mollify (f κ : E n → ℝ) : E n → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ

-- averages against probability densities concentrating at `0` converge in `L²`
private theorem tendsto_mollify {f : E n → ℝ} (hf : MemLp f 2 volume) {κ : ℕ → E n → ℝ}
    (hκ : ∀ k, Continuous (κ k)) (h0 : ∀ k x, 0 ≤ κ k x) (hi : ∀ k, Integrable (κ k))
    (h1 : ∀ k, ∫ x, κ k x = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ k y, κ k y ≠ 0 → ‖y‖ ≤ r k) :
    Tendsto (fun k => eLpNorm (mollify f (κ k) - f) 2 volume) atTop (𝓝 0) := by
  let P (k : ℕ) : Measure (E n) := volume.withDensity fun y => ENNReal.ofReal (κ k y)
  have hP (k : ℕ) : IsProbabilityMeasure (P k) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ (h0 k)), h1, ENNReal.ofReal_one]⟩
  have hm (k : ℕ) : Measurable fun y => ENNReal.ofReal (κ k y) := (hκ k).measurable.ennreal_ofReal
  refine (tendsto_average hf (P := P) (T := fun _ => id) (fun _ => measurable_id) hr
    fun k => (ae_withDensity_iff (hm k)).mpr (ae_of_all _ fun y hy => hs k y ?_)).congr fun k => ?_
  · exact fun h => hy (by rw [h, ENNReal.ofReal_zero])
  · congr 1
    funext x
    simp only [P, id, Pi.sub_apply, mollify]
    rw [integral_withDensity_eq_integral_toReal_smul (hm k)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), convolution_lsmul_swap]
    simp only [ENNReal.toReal_ofReal (h0 k _), smul_eq_mul, mul_comm]

-- the weak derivative passes through a mollification whose kernel stays inside `Ω`
private theorem partialDeriv_mollify (ho : MeasurableSet Ω) {v g κ : E n → ℝ} {i : Fin n}
    (hv : MemLp v 2 (volume.restrict Ω)) (hg : IsWeakPartialDerivOn Ω i v g)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) {x : E n}
    (hx : ∀ y ∈ tsupport κ, x - y ∈ Ω) :
    partialDeriv i (mollify (Ω.indicator v) κ) x = mollify (Ω.indicator g) κ x := by
  let e : E n := EuclideanSpace.single i 1
  have hl : LocallyIntegrable (Ω.indicator v) volume :=
    ((memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hv).locallyIntegrable (by norm_num)
  have hin (u w : E n → ℝ) : (∫ t, Ω.indicator u t * w t) = ∫ t in Ω, u t * w t := by
    rw [← integral_indicator ho]
    exact integral_congr_ae (ae_of_all _ fun t => (indicator_mul_left Ω u w).symm)
  have ht : IsTestFunctionOn Ω fun t => κ (x - t) := by
    refine ⟨hκ.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    intro t ht
    have := hx (x - t) (tsupport_comp_subset_preimage κ (continuous_const.sub continuous_id) ht)
    rwa [sub_sub_cancel] at this
  have hd (t : E n) : partialDeriv i (fun t => κ (x - t)) t = -(fderiv ℝ κ (x - t) e) := by
    have h := ((hκ.differentiable (by simp) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub x)).fderiv
    change fderiv ℝ (κ ∘ fun t => x - t) t e = _
    rw [h]
    simp
  have hw := hg _ ht
  simp only [hd, mul_neg, integral_neg, neg_inj] at hw
  calc partialDeriv i (mollify (Ω.indicator v) κ) x
      = ∫ t, Ω.indicator v t * fderiv ℝ κ (x - t) e := by
        change fderiv ℝ (mollify (Ω.indicator v) κ) x e = _
        rw [(hc.hasFDerivAt_convolution_right _ hl (hκ.of_le (by simp)) x).fderiv,
          convolution_precompR_apply _ hl (hc.fderiv ℝ) (hκ.continuous_fderiv (by simp))]
        rfl
    _ = ∫ t, Ω.indicator g t * κ (x - t) := by rw [hin, hw, hin]
    _ = _ := rfl

-- a smooth probability density supported in the reflected ball `-ε • closedBall ν δ`
private theorem exists_kernel (ν : E n) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ κ : E n → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ x, 0 ≤ κ x) ∧ ∫ x, κ x = 1 ∧
      ∀ y ∈ tsupport κ, ∃ z ∈ Metric.closedBall ν δ, y = -(ε • z) := by
  let B : ContDiffBump (-(ε • ν)) :=
    ⟨ε * δ / 2, ε * δ, half_pos (mul_pos hε hδ), half_lt_self (mul_pos hε hδ)⟩
  refine ⟨B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed, B.nonneg_normed,
    B.integral_normed, fun y hy => ⟨-(ε⁻¹ • y), ?_, ?_⟩⟩
  · rw [B.tsupport_normed_eq, mem_closedBall_iff_norm, sub_neg_eq_add] at hy
    rw [mem_closedBall_iff_norm, ← neg_add', norm_neg,
      show ε⁻¹ • y + ν = ε⁻¹ • (y + ε • ν) by rw [smul_add, inv_smul_smul₀ hε.ne'],
      norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε]
    exact hy
  · rw [smul_neg, smul_inv_smul₀ hε.ne', neg_neg]

-- finite sums with bounded coefficients keep convergence to zero in `L²`
private theorem tendsto_eLpNorm_sum_mul {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {a : ι → α → ℝ} (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    (hb : ∀ j, ∃ C, ∀ x, ‖a j x‖ ≤ C) {f : ι → ℕ → α → ℝ}
    (hf : ∀ j, Tendsto (fun k => eLpNorm (f j k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => ∑ j, a j x * f j k x) 2 μ) atTop (𝓝 0) := by
  choose C hC using hb
  have hle (j : ι) : ∀ᶠ k in atTop, eLpNorm (fun x => a j x * f j k x) 2 μ ≤
      ENNReal.ofReal (C j) * eLpNorm (f j k) 2 μ := by
    filter_upwards [(hf j).eventually_lt_const ENNReal.zero_lt_top] with k hk
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((ha j).mul
      (aestronglyMeasurable_of_eLpNorm_ne_top hk.ne)) (ae_of_all _ fun x => ?_) 2
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC j x) (norm_nonneg _)
  have hz : Tendsto (fun k => ∑ j, ENNReal.ofReal (C j) * eLpNorm (f j k) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ENNReal.Tendsto.const_mul (hf j) (.inr (ENNReal.ofReal_ne_top (r := C j)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_all.mpr hle] with k hk
  have := eLpNorm_sum_le (μ := μ) (p := 2) (s := Finset.univ) (f := fun j x => a j x * f j k x)
    (by norm_num)
  rw [Finset.sum_fn] at this
  exact this.trans (Finset.sum_le_sum fun j _ => hk j)

private theorem tendsto_eLpNorm_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} (hf : Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun k => eLpNorm (g k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k + g k) 2 μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hf.add hg)
    (fun _ => bot_le) fun _ => eLpNorm_add_le (by norm_num)

private theorem partialDeriv_continuous {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    Continuous (partialDeriv i φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partialDeriv_compact {φ : E n → ℝ} (hφ : HasCompactSupport φ) (i : Fin n) :
    HasCompactSupport (partialDeriv i φ) :=
  hφ.fderiv_apply ℝ _

-- `C_c^∞(ℝⁿ)` is dense in `H¹(Ω)`
private theorem exists_smooth_approx (h : IsSmoothBoundedDomain Ω) {v : E n → ℝ}
    {Dv : Fin n → E n → ℝ} (hv : IsH1 Ω v Dv) :
    ∃ φ : ℕ → E n → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - Dv i) 2 (volume.restrict Ω)) atTop
        (𝓝 0) := by
  have ho : IsOpen Ω := smoothDomain_isOpen h
  choose! ν δ U hδ hU hxU hin using fun x (hx : x ∈ closure Ω) => inward h hx
  obtain ⟨t, htc, hcov⟩ := h.isBounded.isCompact_closure.elim_nhds_subcover U
    fun x hx => (hU x hx).mem_nhds (hxU x hx)
  obtain ⟨χ, -, hχU, hχ1⟩ := testFunction_partitionOfUnity (ι := t)
    h.isBounded.isCompact_closure (U := fun j => ⟨U j, hU j (htc j j.2)⟩) (fun x hx => by
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose κ hκs hκc hκ0 hκ1 hκt using fun (j : t) (k : ℕ) =>
    exists_kernel (ν j) (hδ j (htc j j.2)) (hε k)
  let μ := volume.restrict Ω
  let M (f : E n → ℝ) (j : t) (k : ℕ) : E n → ℝ := mollify (Ω.indicator f) (κ j k)
  have hconv {f : E n → ℝ} (hf : MemLp f 2 μ) (j : t) :
      Tendsto (fun k => eLpNorm (M f j k - Ω.indicator f) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mollify ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hf)
        (fun k => (hκs j k).continuous) (hκ0 j)
        (fun k => (hκs j k).continuous.integrable_of_hasCompactSupport (hκc j k)) (hκ1 j)
        (r := fun k => ε k * (‖ν j‖ + δ j)) (by simpa using hε0.mul_const (‖ν j‖ + δ j)) ?_)
      (fun _ => bot_le) fun k => eLpNorm_restrict_le _ _ _ _
    intro k y hy
    obtain ⟨z, hz, rfl⟩ := hκt j k y (subset_tsupport _ hy)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (hε k).le]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_add_const_of_dist_le hz) (hε k).le
  have hM {f : E n → ℝ} (hf : MemLp f 2 μ) (j : t) (k : ℕ) : ContDiff ℝ ∞ (M f j k) :=
    (hκc j k).contDiff_convolution_right _
      (((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hf
        ).locallyIntegrable (by norm_num)) (hκs j k)
  have hχs (j : t) : ContDiff ℝ ∞ (χ j) := (χ j).contDiff
  have hχc (j : t) : HasCompactSupport (χ j) := (χ j).hasCompactSupport
  have hone {x : E n} (hx : x ∈ Ω) : ∑ j, χ j x = 1 := hχ1 x (subset_closure hx)
  refine ⟨fun k x => ∑ j, χ j x * M v j k x, fun k => ⟨?_, ?_⟩, ?_, fun i => ?_⟩
  · exact ContDiff.sum fun j _ => (hχs j).mul (hM hv.1 j k)
  · refine HasCompactSupport.intro (isCompact_iUnion fun j => hχc j) fun x hx => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun hj => hx (mem_iUnion.mpr ⟨j, hj⟩), zero_mul]
  · refine (tendsto_eLpNorm_sum_mul (μ := μ) (a := fun j => χ j)
      (fun j => (hχs j).continuous.aestronglyMeasurable)
      (fun j => (hχs j).continuous.bounded_above_of_compact_support (hχc j)) (hconv hv.1)).congr
        fun k => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simp only [Pi.sub_apply, indicator_of_mem hx, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone hx, one_mul]
  · have h1 := tendsto_eLpNorm_sum_mul (μ := μ) (a := fun j => partialDeriv i (χ j))
      (fun j => (partialDeriv_continuous (hχs j) i).aestronglyMeasurable)
      (fun j => (partialDeriv_continuous (hχs j) i).bounded_above_of_compact_support
        (partialDeriv_compact (hχc j) i)) (hconv hv.1)
    have h2 := tendsto_eLpNorm_sum_mul (μ := μ) (a := fun j => χ j)
      (fun j => (hχs j).continuous.aestronglyMeasurable)
      (fun j => (hχs j).continuous.bounded_above_of_compact_support (hχc j)) (hconv (hv.2 i).1)
    refine (tendsto_eLpNorm_add h1 h2).congr' ?_
    have hev : ∀ᶠ k in atTop, ∀ j : t, ∀ x ∈ U j, x ∈ closure Ω →
        ∀ z ∈ Metric.closedBall (ν j) (δ j), x + ε k • z ∈ Ω :=
      eventually_all.mpr fun j => (tendsto_nhdsWithin_iff.mpr
        ⟨hε0, Eventually.of_forall hε⟩).eventually (hin j (htc j j.2))
    filter_upwards [hev] with k hk
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hdiff (j : t) : DifferentiableAt ℝ (χ j) x := (hχs j).differentiable (by simp) x
    have hz : ∑ j, partialDeriv i (χ j) x = 0 := by
      have he : (fun y => ∑ j, χ j y) =ᶠ[𝓝 x] fun _ => 1 :=
        (ho.eventually_mem hx).mono fun y hy => hone hy
      have h := congrArg (· (EuclideanSpace.single i (1 : ℝ)))
        ((fderiv_fun_sum fun j _ => hdiff j).symm.trans he.fderiv_eq)
      simpa [partialDeriv] using h
    have hd : partialDeriv i (fun x => ∑ j, χ j x * M v j k x) x =
        ∑ j, (partialDeriv i (χ j) x * M v j k x + χ j x * M (Dv i) j k x) := by
      have hdM (j : t) : DifferentiableAt ℝ (M v j k) x := (hM hv.1 j k).differentiable (by simp) x
      have h := congrArg (· (EuclideanSpace.single i (1 : ℝ)))
        (fderiv_fun_sum (u := Finset.univ) fun j _ => (hdiff j).fun_mul (hdM j))
      refine h.trans ?_
      simp only [_root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_fun_mul (hdiff j) (hdM j)]
      change χ j x * partialDeriv i (M v j k) x + M v j k x * partialDeriv i (χ j) x = _
      by_cases hj : x ∈ tsupport (χ j)
      · rw [partialDeriv_mollify ho.measurableSet hv.1 (hv.2 i).2 (hκs j k) (hκc j k)
          fun y hy => ?_]
        · ring
        · obtain ⟨z, hz, rfl⟩ := hκt j k y hy
          rw [sub_neg_eq_add]
          exact hk j x (hχU j hj) (subset_closure hx) z hz
      · rw [image_eq_zero_of_notMem_tsupport hj, show partialDeriv i (χ j) x = 0 by
          simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hj]]
        ring
    simp only [Pi.sub_apply, Pi.add_apply, indicator_of_mem hx, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hone hx, hz, one_mul, zero_mul, sub_zero, hd, Finset.sum_add_distrib]
    ring

-- dominated convergence in `L²`
private theorem tendsto_eLpNorm_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {b : α → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hb : MemLp b 2 μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖b x‖) (h0 : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖b x‖ₑ ^ 2)
      (fun k => (hf k).eNorm.pow_const 2) (fun k => ?_) ?_ ?_
    · filter_upwards [hle k] with x hx
      gcongr
      exact eNorm_le_iff_norm_le.mpr hx
    · rw [← sq_eLpNorm hb.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hb.ne
    · filter_upwards [h0] with x hx
      have := ((ENNReal.continuous_pow 2).tendsto _).comp hx.eNorm
      simpa [comp_def] using this
  rw [lintegral_zero] at h
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h (ε ^ 2)
    (pos_iff_ne_zero.mpr (pow_ne_zero 2 hε.ne'))] with k hk
  rw [← sq_eLpNorm (hf k)] at hk
  exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp hk

-- smooth approximation of `g ∘ v` with weak gradient `g'(v) Dv`
private theorem exists_smooth_comp (h : IsSmoothBoundedDomain Ω) {v : E n → ℝ}
    {Dv : Fin n → E n → ℝ} (hv : IsH1 Ω v Dv) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) {C : ℝ≥0} (hC : ∀ s, ‖deriv g s‖₊ ≤ C) :
    ∃ ψ : ℕ → E n → ℝ, (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k)) ∧
      Tendsto (fun k => eLpNorm (ψ k - fun x => g (v x)) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (ψ k) - fun x => deriv g (v x) * Dv i x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφv, hφD⟩ := exists_smooth_approx h hv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hφv
    ).exists_seq_tendsto_ae
  have hL : LipschitzWith C g := lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp)) hC
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hm (k : ℕ) (i : Fin n) : AEStronglyMeasurable (partialDeriv i (φ k)) (volume.restrict Ω) :=
    (partialDeriv_continuous (hφ k).1 i).aestronglyMeasurable
  refine ⟨fun k x => g (φ (ns k) x), fun k => ⟨hg.comp (hφ _).1, (hφ _).2.comp_left hg0⟩, ?_,
    fun i => ?_⟩
  · have hz : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (φ (ns k) - v) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hφv.comp hns.tendsto_atTop)
        (.inr (ENNReal.ofReal_ne_top (r := C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun x => ?_) 2
    · exact (hg.continuous.comp (hφ _).1.continuous).aestronglyMeasurable.sub
        (hg.continuous.comp_aestronglyMeasurable hv.1.aestronglyMeasurable)
    · have := hL.dist_le_mul (φ (ns k) x) (v x)
      rwa [dist_eq_norm, dist_eq_norm] at this
  · have h1 : Tendsto (fun k => eLpNorm (fun x => deriv g (φ (ns k) x) *
        (partialDeriv i (φ (ns k)) x - Dv i x)) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
      have hz : Tendsto (fun k => ENNReal.ofReal C *
          eLpNorm (partialDeriv i (φ (ns k)) - Dv i) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul ((hφD i).comp hns.tendsto_atTop)
          (.inr (ENNReal.ofReal_ne_top (r := C)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le)
        fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun x => ?_) 2
      · exact (hg'.comp (hφ _).1.continuous).aestronglyMeasurable.mul
          ((hm _ i).sub (hv.2 i).1.aestronglyMeasurable)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have h2 : Tendsto (fun k => eLpNorm (fun x => (deriv g (φ (ns k) x) - deriv g (v x)) *
        Dv i x) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_dominated (b := fun x => (2 * C : ℝ) * Dv i x) (fun k => ?_)
        ((hv.2 i).1.const_mul _) (fun k => ae_of_all _ fun x => ?_) ?_
      · exact ((hg'.comp (hφ _).1.continuous).aestronglyMeasurable.sub
          (hg'.comp_aestronglyMeasurable hv.1.aestronglyMeasurable)).mul
          (hv.2 i).1.aestronglyMeasurable
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C)]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        have h1 : ‖deriv g (φ (ns k) x)‖ ≤ C := hC _
        have h2 : ‖deriv g (v x)‖ ≤ C := hC _
        linarith
      · filter_upwards [hae] with x hx
        simpa using (((hg'.tendsto _).comp hx).sub_const (deriv g (v x))).mul_const (Dv i x)
    refine (tendsto_eLpNorm_add h1 h2).congr fun k => ?_
    congr 1
    funext x
    have hd : partialDeriv i (fun x => g (φ (ns k) x)) x =
        deriv g (φ (ns k) x) * partialDeriv i (φ (ns k)) x := by
      have := ((hg.differentiable (by simp) (φ (ns k) x)).hasDerivAt.comp_hasFDerivAt x
        ((hφ (ns k)).1.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (g ∘ φ (ns k)) x _ = _
      rw [this]
      rfl
    simp only [Pi.add_apply, Pi.sub_apply, hd]
    ring

/-! ### The weak equation between two times -/

-- a continuous function with weak derivative `q` has increments `∫ q`
private theorem sub_eq_setIntegral_of_weak {U q : ℝ → ℝ} {τ a b : ℝ} (hU : ContinuousOn U (Icc 0 τ))
    (hq : IntegrableOn q (Ioo 0 τ))
    (h : ∀ θ, IsTimeTest τ θ → ∫ t in Ioo 0 τ, (deriv θ t * U t + θ t * q t) = 0)
    (ha : 0 < a) (hab : a < b) (hb : b < τ) : U b - U a = ∫ t in Ioo a b, q t := by
  have hτ : 0 < τ := ha.trans (hab.trans hb)
  have hqi : IntervalIntegrable q volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hq
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, q s
  have hP : AbsolutelyContinuousOnInterval P 0 τ :=
    hqi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hPc : ContinuousOn P (Icc 0 τ) := uIcc_of_le hτ.le ▸ hP.continuousOn
  have hdP : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), deriv P t = q t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hqi.ae_hasDerivAt_integral] with t ht hmem
    have hmem' : t ∈ uIcc 0 τ := uIcc_of_le hτ.le ▸ Ioo_subset_Icc_self hmem
    exact (ht hmem' 0 left_mem_uIcc).deriv
  have hV (θ : ℝ → ℝ) (hθ : IsTimeTest τ θ) :
      ∫ t in Ioo 0 τ, deriv θ t * (U t - P t) = 0 := by
    have hc : Continuous θ := hθ.1.continuous
    have hc' : Continuous (deriv θ) := hθ.1.continuous_deriv (by simp)
    have h0 (t : ℝ) (ht : t ∉ Ioo 0 τ) : θ t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => ht (hθ.2.2 hm)
    have hibp := hP.integral_mul_deriv_eq_deriv_mul
      (hθ.1.contDiffOn.of_le (by simp)).absolutelyContinuousOnInterval
    rw [h0 τ (by simp), h0 0 (by simp), intervalIntegral.integral_of_le hτ.le,
      intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo] at hibp
    have hP' : (∫ t in Ioo 0 τ, deriv P t * θ t) = ∫ t in Ioo 0 τ, θ t * q t := by
      refine integral_congr_ae ?_
      filter_upwards [hdP] with t ht
      rw [ht, mul_comm]
    have hon {u v : ℝ → ℝ} (hu : Continuous u) (hv : ContinuousOn v (Icc 0 τ)) :
        IntegrableOn (fun t => u t * v t) (Ioo 0 τ) :=
      (hu.continuousOn.mul hv).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hθq : IntegrableOn (fun t => θ t * q t) (Ioo 0 τ) := by
      obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hθ.2.1
      exact hq.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hC)
    have hh := h θ hθ
    rw [integral_add (hon hc' hU) hθq] at hh
    simp only [mul_sub]
    rw [integral_sub (hon hc' hU) (hon hc' hPc)]
    have : (∫ t in Ioo 0 τ, deriv θ t * P t) = ∫ t in Ioo 0 τ, P t * deriv θ t :=
      integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
    rw [this, hibp, hP']
    linarith
  have hle (s : ℝ) : s * (U b - P b) ≤ s * (U a - P a) := by
    have := weakAntitone (m := fun t => s * (U t - P t)) (k := 0) (q := 0) ha hab hb
      ((hU.sub hPc).const_mul s) fun θ hθ _ _ => by
        have h0 := hV θ hθ
        simp only [zero_mul, zero_sub]
        have : (fun t => -deriv θ t * (s * (U t - P t))) =
            fun t => -s * (deriv θ t * (U t - P t)) := by
          funext t
          ring
        rw [this, integral_const_mul, h0, mul_zero]
    simpa using this
  have h1 := hle 1
  have h2 := hle (-1)
  have hPab : P b - P a = ∫ t in Ioo a b, q t := by
    have hs {c d : ℝ} (hc : c ∈ Icc 0 τ) (hd : d ∈ Icc 0 τ) : IntervalIntegrable q volume c d :=
      hqi.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ.le ▸ hc) (uIcc_of_le hτ.le ▸ hd))
    have hz : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
    have ha' : a ∈ Icc 0 τ := ⟨ha.le, (hab.trans hb).le⟩
    have hb' : b ∈ Icc 0 τ := ⟨(ha.trans hab).le, hb.le⟩
    rw [intervalIntegral.integral_interval_sub_left (hs hz hb') (hs hz ha'),
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  linarith

-- a function in `C_c^∞(ℝⁿ)` is an admissible test function on `Ω`, with itself as trace
private theorem test_admissible (h : IsSmoothBoundedDomain Ω) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : IsH1 Ω φ (fun i => partialDeriv i φ) ∧
      IsTrace Ω φ (fun i => partialDeriv i φ) φ := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := finiteSurface h
  have hd (i : Fin n) := partialDeriv_continuous hφ i
  have hdc (i : Fin n) := partialDeriv_compact hc i
  refine ⟨⟨hφ.continuous.memLp_of_hasCompactSupport hc, fun i =>
    ⟨(hd i).memLp_of_hasCompactSupport (hdc i), fun ψ hψ => ?_⟩⟩,
    hφ.continuous.memLp_of_hasCompactSupport hc, fun _ => φ, fun _ => ⟨hφ, hc⟩, by simp, by simp,
    by simp⟩
  have h0 {u v : E n → ℝ} (hv : tsupport v ⊆ Ω) :
      (∫ x in Ω, u x * v x) = ∫ x, u x * v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hx (hv hm), mul_zero]
  rw [h0 hψ.2.2, h0 (v := partialDeriv i ψ) ((tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hd i).mul hψ.1.continuous).integrable_of_hasCompactSupport (hdc i).mul_right)
    ((hφ.continuous.mul (partialDeriv_continuous hψ.1 i)).integrable_of_hasCompactSupport
      hc.mul_right)
    ((hφ.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hφ.differentiable (by simp) x) fun x _ => hψ.1.differentiable (by simp) x

-- the Cauchy–Schwarz inequality
private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp, Lp.norm_toLp, L2.inner_def] at h
  convert h using 2
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem continuousOn_pairing {τ : ℝ} {Z : ℝ → E n → ℝ} (hZ : IsContL2 τ Ω Z) {w : E n → ℝ}
    (hw : MemLp w 2 (volume.restrict Ω)) :
    ContinuousOn (fun t => ∫ x in Ω, Z t x * w x) (Icc 0 τ) := by
  intro s hs
  have h0 : Tendsto (fun t => (eLpNorm (Z t - Z s) 2 (volume.restrict Ω)).toReal *
      (eLpNorm w 2 (volume.restrict Ω)).toReal) (𝓝[Icc 0 τ] s) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ.2 s hs)).mul_const
      (eLpNorm w 2 (volume.restrict Ω)).toReal
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq, ← integral_sub (f := fun x => Z t x * w x) (g := fun x => Z s x * w x)
    ((hZ.1 t ht).integrable_mul hw) ((hZ.1 s hs).integrable_mul hw)]
  simp only [← sub_mul]
  exact abs_integral_mul_le ((hZ.1 t ht).sub (hZ.1 s hs)) hw

private theorem cylMeasure_eq (τ : ℝ) (Ω : Set (E n)) :
    cylMeasure τ Ω = (volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω) := by
  rw [cylMeasure, Measure.volume_eq_prod, ← Measure.prod_restrict]

-- the no-flux weak equation tested with `φ ∈ C_c^∞(ℝⁿ)`, integrated over `(r, s)`
private theorem sub_eq_of_weakEquation {τ : ℝ} (h : IsSmoothBoundedDomain Ω) {a Z F : ℝ → E n → ℝ}
    {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ} (hw : IsWeakEquation τ Ω a Z DZ Z₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < τ) :
    (∫ x in Ω, (Z s x - Z r x) * φ x) = ∫ t in Ioo r s, ∫ x in Ω,
      (F t x * φ x - ∑ i, a t x * DZ i t x * partialDeriv i φ x) := by
  obtain ⟨hZ, hcont, -, hweak⟩ := hw
  obtain ⟨h1, htr⟩ := test_admissible h hφ hc
  have hZ2 := hZ.1
  rw [cylMeasure_eq] at hA hF hZ2 hweak
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 τ)
  let G (p : ℝ × E n) := F p.1 p.2 * φ p.2 - ∑ i, a p.1 p.2 * DZ i p.1 p.2 * partialDeriv i φ p.2
  have hG : Integrable G (ν.prod μ) := by
    refine (hF.integrable_mul (h1.1.comp_snd ν)).sub (integrable_finsetSum _ fun i _ => ?_)
    exact (hA i).integrable_mul ((h1.2 i).1.comp_snd ν)
  have hZφ : Integrable (fun p : ℝ × E n => Z p.1 p.2 * φ p.2) (ν.prod μ) :=
    hZ2.integrable_mul (h1.1.comp_snd ν)
  have hbdd {θ : ℝ → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ) {g : ℝ × E n → ℝ}
      (hg : Integrable g (ν.prod μ)) : Integrable (fun p => θ p.1 * g p) (ν.prod μ) := by
    obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hθc
    exact hg.bdd_mul (hθ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  have hz (t : ℝ) (ht : t ∈ Icc 0 τ) : Integrable (fun x => Z t x * φ x) μ :=
    (hcont.1 t ht).integrable_mul h1.1
  simp only [sub_mul]
  rw [integral_sub (hz s ⟨(hr.trans hrs).le, hs.le⟩) (hz r ⟨hr.le, (hrs.trans hs).le⟩)]
  refine sub_eq_setIntegral_of_weak (continuousOn_pairing hcont h1.1) hG.integral_prod_left
    (fun θ hθ => ?_) hr hrs hs
  have hθ1 := hbdd (hθ.1.continuous_deriv (by simp)) hθ.2.1.deriv hZφ
  have hθ2 := hbdd hθ.1.continuous hθ.2.1 hG
  have hzero := hweak θ hθ _ _ _ h1 htr
  simp only [mul_zero, zero_mul, integral_zero] at hzero
  have hprod : (∫ p, (deriv θ p.1 * (Z p.1 p.2 * φ p.2) + θ p.1 * G p) ∂ν.prod μ) = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← hzero]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hs : a p.1 p.2 * ∑ i, DZ i p.1 p.2 * partialDeriv i φ p.2 =
        ∑ i, a p.1 p.2 * DZ i p.1 p.2 * partialDeriv i φ p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    simp only [G, hs]
    ring
  rw [integral_add hθ1 hθ2, integral_prod _ hθ1, integral_prod _ hθ2,
    ← integral_add hθ1.integral_prod_left hθ2.integral_prod_left] at hprod
  simpa only [integral_const_mul] using hprod

-- the uniform probability measure on `(0, h)`
private noncomputable def lag (h : ℝ) : Measure ℝ :=
  (ENNReal.ofReal h)⁻¹ • volume.restrict (Ioo 0 h)

private theorem isProbabilityMeasure_lag {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (lag h) := ⟨by
  rw [lag, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top]⟩

-- the average of `f` over the preceding time `h`
private noncomputable def avg (h : ℝ) (f : ℝ × E n → ℝ) (p : ℝ × E n) : ℝ :=
  ∫ σ, f (p - (σ, 0)) ∂lag h

private theorem avg_eq {h : ℝ} (hh : 0 < h) (f : ℝ × E n → ℝ) (r : ℝ) (x : E n) :
    h * avg h f (r, x) = ∫ t in Ioo (r - h) r, f (t, x) := by
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := h) (fun t => f (t, x)) r
  rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, sub_zero] at hs
  rw [avg, lag, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le, smul_eq_mul,
    mul_inv_cancel_left₀ hh.ne', ← hs]
  simp

-- the extension by zero of a function on the cylinder
private noncomputable def zeroExt (τ : ℝ) (Ω : Set (E n)) (F : ℝ → E n → ℝ) : ℝ × E n → ℝ :=
  (Ioo 0 τ ×ˢ Ω).indicator (uncurry F)

private theorem avg_zeroExt {τ h r : ℝ} (hh : 0 < h) (hr : h < r) (hrτ : r < τ)
    (F : ℝ → E n → ℝ) {x : E n} (hx : x ∈ Ω) :
    h * avg h (zeroExt τ Ω F) (r, x) = ∫ t in Ioo (r - h) r, F t x := by
  rw [avg_eq hh]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hmem : (t, x) ∈ Ioo 0 τ ×ˢ Ω := ⟨⟨by linarith [ht.1], ht.2.trans hrτ⟩, hx⟩
  exact indicator_of_mem hmem _

private theorem memLp_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ a ∂μ, MemLp (fun b => f (a, b)) 2 ν := by
  filter_upwards [((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).prod_right_ae,
    hf.aestronglyMeasurable.prodMk_left] with a ha ha'
  exact (memLp_two_iff_integrable_sq ha').mpr ha

private theorem integral_prod_mul_eq_avg {τ s r : ℝ} (ho : MeasurableSet Ω) (hs : 0 < s)
    (hr : s < r) (hrτ : r < τ) {F : ℝ → E n → ℝ} {w : E n → ℝ}
    (hi : Integrable (fun p : ℝ × E n => F p.1 p.2 * w p.2)
      ((volume.restrict (Ioo (r - s) r)).prod (volume.restrict Ω))) :
    (∫ p, F p.1 p.2 * w p.2 ∂(volume.restrict (Ioo (r - s) r)).prod (volume.restrict Ω)) =
      s * ∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * w x := by
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  refine setIntegral_congr_fun ho fun x hx => ?_
  simp only [integral_mul_const]
  rw [← mul_assoc, avg_zeroExt hs hr hrτ F hx]

-- the increment over `(r - s, r)` in terms of time averages of the source and of the flux
private theorem sub_eq_avg {τ : ℝ} (h : IsSmoothBoundedDomain Ω) (ho : MeasurableSet Ω)
    {a Z F : ℝ → E n → ℝ} {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ}
    (hw : IsWeakEquation τ Ω a Z DZ Z₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {r s : ℝ} (hs : 0 < s) (hr : s < r) (hrτ : r < τ) :
    (∫ x in Ω, (Z r x - Z (r - s) x) * φ x) =
      s * ((∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * φ x) -
        ∑ i, ∫ x in Ω, avg s (zeroExt τ Ω fun t x => a t x * DZ i t x) (r, x) *
          partialDeriv i φ x) := by
  obtain ⟨h1, -⟩ := test_admissible h hφ hc
  rw [sub_eq_of_weakEquation h hw hA hF hφ hc (sub_pos.mpr hr) (sub_lt_self r hs) hrτ]
  rw [cylMeasure_eq] at hA hF
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo (r - s) r)
  have hsub : ν.prod μ ≤ (volume.restrict (Ioo 0 τ)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo (sub_pos.mpr hr).le hrτ.le) le_rfl)
      le_rfl
  have hF1 : Integrable (fun p : ℝ × E n => F p.1 p.2 * φ p.2) (ν.prod μ) :=
    (hF.mono_measure hsub).integrable_mul (h1.1.comp_snd ν)
  have hA1 (i : Fin n) : Integrable (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2 *
      partialDeriv i φ p.2) (ν.prod μ) :=
    ((hA i).mono_measure hsub).integrable_mul ((h1.2 i).1.comp_snd ν)
  have hsum := integrable_finsetSum Finset.univ fun i _ => hA1 i
  have hprod := integral_prod _ (hF1.sub hsum)
  simp only [Pi.sub_apply] at hprod
  rw [← hprod, integral_sub hF1 hsum, integral_finsetSum _ fun i _ => hA1 i,
    integral_prod_mul_eq_avg ho hs hr hrτ hF1, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    integral_prod_mul_eq_avg (F := fun t x => a t x * DZ i t x) ho hs hr hrτ (hA1 i)

/-! ### The energy inequality -/

private theorem deriv_smoothTransition_bound : ∃ C : ℝ≥0, ∀ s, ‖deriv S s‖₊ ≤ C := by
  have hc : Continuous (deriv S) := Real.smoothTransition.contDiff.continuous_deriv_one
  have hs : HasCompactSupport (deriv S) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => ?_
    rcases not_and_or.mp hs with h | h
    · have he : S =ᶠ[𝓝 s] fun _ => 0 := (gt_mem_nhds (not_le.mp h)).mono fun _ hy =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have he : S =ᶠ[𝓝 s] fun _ => 1 := (lt_mem_nhds (not_le.mp h)).mono fun _ hy =>
        Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C.toNNReal, fun s => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC s).trans (Real.le_coe_toNNReal C)⟩

-- a nonnegative convex function that vanishes exactly on `(-∞, 0]`
private noncomputable def prim (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, S t

private theorem hasDerivAt_prim (y : ℝ) : HasDerivAt prim (S y) y :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt

private theorem prim_sub_le (y w : ℝ) : prim y - prim w ≤ S y * (y - w) := by
  have hd : Differentiable ℝ prim := fun t => (hasDerivAt_prim t).differentiableAt
  rcases le_total w y with h | h
  · refine (convex_Icc w y).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
      hd.differentiableOn (fun t ht => ?_) w (left_mem_Icc.mpr h) y (right_mem_Icc.mpr h) h
    rw [(hasDerivAt_prim t).deriv]
    exact Real.smoothTransition.monotone (interior_subset ht).2
  · have := (convex_Icc y w).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
      hd.differentiableOn (C := S y) (fun t ht => ?_) y (left_mem_Icc.mpr h) w
      (right_mem_Icc.mpr h) h
    · linarith
    · rw [(hasDerivAt_prim t).deriv]
      exact Real.smoothTransition.monotone (interior_subset ht).1

private theorem abs_prim_sub_le (y w : ℝ) : |prim y - prim w| ≤ |y - w| := by
  have h : LipschitzWith 1 prim := lipschitzWith_of_nnNorm_deriv_le
    (fun t => (hasDerivAt_prim t).differentiableAt) fun t => by
      rw [(hasDerivAt_prim t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
  simpa [Real.dist_eq] using h.dist_le_mul y w

private theorem prim_of_nonpos {y : ℝ} (hy : y ≤ 0) : prim y = 0 := by
  rw [prim, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro t ht
  rw [uIcc_of_ge hy] at ht
  exact Real.smoothTransition.zero_of_nonpos ht.2

private theorem prim_pos {y : ℝ} (hy : 0 < y) : 0 < prim y :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (fun _ ht => Real.smoothTransition.pos_of_pos ht.1) hy

private theorem prim_nonneg (y : ℝ) : 0 ≤ prim y :=
  (le_or_gt y 0).elim (fun h => (prim_of_nonpos h).ge) fun h => (prim_pos h).le

private theorem prim_continuous : Continuous prim :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_prim y).continuousAt

private theorem integrable_prim {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : MemLp v 2 μ) : Integrable (fun x => prim (v x)) μ := by
  refine (hv.integrable (by norm_num)).mono
    (prim_continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simpa [prim_of_nonpos le_rfl] using abs_prim_sub_le (v x) 0

-- the energy inequality between the times `r - s` and `r`, with the flux averaged in time
private theorem step_le {τ : ℝ} (h : IsSmoothBoundedDomain Ω) (ho : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {a Z F : ℝ → E n → ℝ} {DZ : Fin n → ℝ → E n → ℝ}
    {Z₀ : E n → ℝ} (hw : IsWeakEquation τ Ω a Z DZ Z₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) {r s : ℝ} (hs : 0 < s) (hr : s < r) (hrτ : r < τ)
    (hF' : MemLp (fun x => avg s (zeroExt τ Ω F) (r, x)) 2 (volume.restrict Ω))
    (hA' : ∀ i, MemLp (fun x => avg s (zeroExt τ Ω fun t x => a t x * DZ i t x) (r, x)) 2
      (volume.restrict Ω)) (h1 : IsH1 Ω (Z r) fun i => DZ i r)
    (hneg : ∀ᵐ x ∂volume.restrict Ω, avg s (zeroExt τ Ω F) (r, x) ≤ 0) :
    (∫ x in Ω, prim (Z r x)) - ∫ x in Ω, prim (Z (r - s) x) ≤
      -(s * ∑ i, ∫ x in Ω, avg s (zeroExt τ Ω fun t x => a t x * DZ i t x) (r, x) *
        (deriv S (Z r x) * DZ i r x)) := by
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hrm : MemLp (Z r) 2 (volume.restrict Ω) := hw.2.1.1 r ⟨(hs.trans hr).le, hrτ.le⟩
  have hsm : MemLp (Z (r - s)) 2 (volume.restrict Ω) :=
    hw.2.1.1 (r - s) ⟨(sub_pos.mpr hr).le, by linarith⟩
  obtain ⟨C, hC⟩ := deriv_smoothTransition_bound
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_smooth_comp h h1 hS Real.smoothTransition.zero hC
  have hg : MemLp (fun x => S (Z r x)) 2 (volume.restrict Ω) :=
    MemLp.of_bound (hS.continuous.comp_aestronglyMeasurable hrm.aestronglyMeasurable) 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
  have hg1 (i : Fin n) : MemLp (fun x => deriv S (Z r x) * DZ i r x) 2 (volume.restrict Ω) :=
    (h1.2 i).1.of_le_mul (((hS.continuous_deriv (by simp)).comp_aestronglyMeasurable
      hrm.aestronglyMeasurable).mul (h1.2 i).1.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hψm (k : ℕ) : MemLp (ψ k) 2 (volume.restrict Ω) :=
    (hψ k).1.continuous.memLp_of_hasCompactSupport (hψ k).2
  have hψm1 (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (ψ k)) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous (hψ k).1 i).memLp_of_hasCompactSupport
      (partialDeriv_compact (hψ k).2 i)
  have hlim {u : E n → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) {f : ℕ → E n → ℝ} {f' : E n → ℝ}
      (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω)) (hf' : MemLp f' 2 (volume.restrict Ω))
      (ht : Tendsto (fun k => eLpNorm (f k - f') 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x in Ω, u x * f k x) atTop (𝓝 (∫ x in Ω, u x * f' x)) :=
    ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hu) hf hu hf' (by simp) ht
  have key : (∫ x in Ω, (Z r x - Z (r - s) x) * S (Z r x)) =
      s * ((∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * S (Z r x)) -
        ∑ i, ∫ x in Ω, avg s (zeroExt τ Ω fun t x => a t x * DZ i t x) (r, x) *
          (deriv S (Z r x) * DZ i r x)) := by
    refine tendsto_nhds_unique
      (hlim (u := fun x => Z r x - Z (r - s) x) (hrm.sub hsm) hψm hg hψ0) ?_
    have hR := ((hlim hF' hψm hg hψ0).sub (tendsto_finsetSum Finset.univ fun i _ =>
      hlim (hA' i) (fun k => hψm1 k i) (hg1 i) (hψ1 i))).const_mul s
    exact hR.congr fun k => (sub_eq_avg h ho hw hA hF (hψ k).1 (hψ k).2 hs hr hrτ).symm
  have hle : (∫ x in Ω, prim (Z r x)) - ∫ x in Ω, prim (Z (r - s) x) ≤
      ∫ x in Ω, (Z r x - Z (r - s) x) * S (Z r x) := by
    rw [← integral_sub (integrable_prim hrm) (integrable_prim hsm)]
    refine integral_mono ((integrable_prim hrm).sub (integrable_prim hsm))
      ((hrm.sub hsm).integrable_mul hg) fun x => ?_
    rw [mul_comm]
    exact prim_sub_le _ _
  have hF0 : (∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * S (Z r x)) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hneg] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg hx (Real.smoothTransition.nonneg _)
  rw [key] at hle
  nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hF0)]

private theorem tendsto_average_difference {Φ : ℝ → ℝ} {τ s₁ s₂ : ℝ} (hΦ : ContinuousOn Φ (Icc 0 τ))
    (h0 : 0 ≤ s₁) (h12 : s₁ < s₂) (h2 : s₂ < τ) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hη0 : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k => (η k)⁻¹ * ∫ r in Ioo (s₁ + η k) (s₂ + η k), (Φ r - Φ (r - η k))) atTop
      (𝓝 (Φ s₂ - Φ s₁)) := by
  have hτ : 0 ≤ τ := by linarith
  let Ψ : ℝ → ℝ := IccExtend hτ ((Icc 0 τ).domRestrict Φ)
  have hΨ : Continuous Ψ := hΦ.domRestrict.Icc_extend'
  have he {t : ℝ} (ht : t ∈ Icc 0 τ) : Ψ t = Φ t := IccExtend_of_mem hτ _ ht
  let P (u : ℝ) := ∫ t in (0 : ℝ)..u, Ψ t
  have hi (c d : ℝ) : IntervalIntegrable Ψ volume c d := hΨ.intervalIntegrable c d
  have hη' : Tendsto η atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hη0, Eventually.of_forall hη⟩
  have hs {c : ℝ} (hc : c ∈ Icc 0 τ) :
      Tendsto (fun k => (η k)⁻¹ * (P (c + η k) - P c)) atTop (𝓝 (Φ c)) := by
    rw [← he hc]
    exact ((hΨ.integral_hasStrictDerivAt 0 c).hasDerivAt.tendsto_slope_zero_right).comp hη'
  refine ((hs ⟨by linarith, h2.le⟩).sub (hs ⟨h0, by linarith⟩)).congr' ?_
  filter_upwards [hη0.eventually (gt_mem_nhds (sub_pos.mpr h2))] with k hk
  rw [← mul_sub]
  congr 1
  have h1 : (∫ r in Ioo (s₁ + η k) (s₂ + η k), (Φ r - Φ (r - η k))) =
      ∫ r in (s₁ + η k)..(s₂ + η k), (Ψ r - Ψ (r - η k)) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have := hη k
    rw [he ⟨by linarith [hr.1], by linarith [hr.2]⟩, he ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  rw [h1, intervalIntegral.integral_sub (f := Ψ) (g := fun r => Ψ (r - η k)) (hi _ _)
    ((hΨ.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right Ψ, add_sub_cancel_right, add_sub_cancel_right,
    ← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
    ← intervalIntegral.integral_interval_sub_left (hi 0 s₂) (hi 0 s₁)]
  ring

private theorem tendsto_avg {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) {η : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun p => avg (η k) f p - f p) 2 volume) atTop (𝓝 0) := by
  have (k : ℕ) : IsProbabilityMeasure (lag (η k)) := isProbabilityMeasure_lag (hη k)
  have : (volume : Measure (ℝ × E n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine tendsto_average hf (P := fun k => lag (η k)) (T := fun _ σ => (σ, 0))
    (fun _ => measurable_id.prodMk measurable_const) hη0 fun k => ?_
  refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun σ hσ => ?_) _
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg hσ.1.le]
  exact hσ.2.le

private theorem zeroExt_memLp {τ : ℝ} (ho : MeasurableSet Ω) {F : ℝ → E n → ℝ}
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) : MemLp (zeroExt τ Ω F) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_Ioo.prod ho).nullMeasurableSet).mpr hF

private theorem continuousOn_energy {τ : ℝ} [IsFiniteMeasure (volume.restrict Ω)] {Z : ℝ → E n → ℝ}
    (hZ : IsContL2 τ Ω Z) : ContinuousOn (fun t => ∫ x in Ω, prim (Z t x)) (Icc 0 τ) := by
  intro s hs
  have h1 : MemLp (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
  have h0 : Tendsto (fun t => (eLpNorm (Z t - Z s) 2 (volume.restrict Ω)).toReal *
      (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal) (𝓝[Icc 0 τ] s) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hZ.2 s hs)).mul_const
      (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd := (hZ.1 t ht).sub (hZ.1 s hs)
  have hit := integrable_prim (hZ.1 t ht)
  have his := integrable_prim (hZ.1 s hs)
  rw [Real.dist_eq, ← integral_sub hit his]
  calc |∫ x in Ω, (prim (Z t x) - prim (Z s x))|
      ≤ ∫ x in Ω, |prim (Z t x) - prim (Z s x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ω, |(Z t - Z s) x| * 1 := by
        refine integral_mono (hit.sub his).abs (by simpa using (hd.integrable (by norm_num)).abs)
          fun x => ?_
        rw [mul_one]
        exact abs_prim_sub_le _ _
    _ ≤ |∫ x in Ω, |(Z t - Z s) x| * 1| := le_abs_self _
    _ ≤ _ := by
        refine (abs_integral_mul_le hd.abs h1).trans_eq ?_
        congr 2
        exact eLpNorm_norm _ hd.aestronglyMeasurable

-- where the source is nonpositive, the energy `∫ prim (Z t)` does not increase
private theorem energy_le {τ : ℝ} (h : IsSmoothBoundedDomain Ω) {a Z F : ℝ → E n → ℝ}
    {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ} (hw : IsWeakEquation τ Ω a Z DZ Z₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) (ha : ∀ᵐ p ∂cylMeasure τ Ω, 0 ≤ a p.1 p.2)
    {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (hneg : ∀ᵐ p ∂cylMeasure τ Ω, s₁ < p.1 → F p.1 p.2 ≤ 0)
    (h12 : s₁ < s₂) (h2 : s₂ < τ) :
    (∫ x in Ω, prim (Z s₂ x)) ≤ ∫ x in Ω, prim (Z s₁ x) := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen h).measurableSet
  have := isFiniteMeasure_domain h
  obtain ⟨hZ, hcont, -, -⟩ := id hw
  let μ := volume.restrict Ω
  let Φ (t : ℝ) := ∫ x in Ω, prim (Z t x)
  have hΦ : ContinuousOn Φ (Icc 0 τ) := continuousOn_energy hcont
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hη (k : ℕ) : 0 < η k := by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC⟩ := deriv_smoothTransition_bound
  let A (i : Fin n) := zeroExt τ Ω fun t x => a t x * DZ i t x
  have hA2 (i : Fin n) : MemLp (A i) 2 volume := zeroExt_memLp ho (hA i)
  have hF2 : MemLp (zeroExt τ Ω F) 2 volume := zeroExt_memLp ho hF
  let D (k : ℕ) (i : Fin n) (p : ℝ × E n) := avg (η k) (A i) p - A i p
  have hD (i : Fin n) : Tendsto (fun k => eLpNorm (D k i) 2 volume) atTop (𝓝 0) :=
    tendsto_avg (hA2 i) hη hη0
  let B (i : Fin n) (p : ℝ × E n) := deriv S (Z p.1 p.2) * DZ i p.1 p.2
  have hB (i : Fin n) : MemLp (B i) 2 (cylMeasure τ Ω) :=
    (hZ.2.1 i).of_le_mul (((Real.smoothTransition.contDiff.continuous_deriv_one
      ).comp_aestronglyMeasurable hZ.1.aestronglyMeasurable).mul (hZ.2.1 i).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hδ : Tendsto (fun k => ∑ i, (eLpNorm (D k i) 2 volume).toReal *
      (eLpNorm (B i) 2 (cylMeasure τ Ω)).toReal) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hD i)).mul_const
        (eLpNorm (B i) 2 (cylMeasure τ Ω)).toReal
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto
    (tendsto_average_difference hΦ h0 h12 h2 hη hη0) hδ ?_)
  have hmem {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
      ∀ᶠ k in atTop, MemLp (avg (η k) f) 2 volume := by
    filter_upwards [(tendsto_avg hf hη hη0).eventually_lt_const ENNReal.zero_lt_top] with k hk
    have : MemLp (fun p => avg (η k) f p - f p) 2 volume := hk
    exact (this.add hf).ae_eq (ae_of_all _ fun p => sub_add_cancel _ _)
  filter_upwards [hη0.eventually (gt_mem_nhds (sub_pos.mpr h2)), hmem hF2,
    eventually_all.mpr fun i => hmem (hA2 i)] with k hk hFk hAk
  have hk0 := hη k
  let R := Ioo (s₁ + η k) (s₂ + η k)
  have hR : R ⊆ Ioo 0 τ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let ν := volume.restrict R
  have hνQ : ν.prod μ ≤ cylMeasure τ Ω := by
    rw [cylMeasure_eq]
    exact Measure.prod_mono (Measure.restrict_mono hR le_rfl) le_rfl
  have hνV : ν.prod μ ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hDB (i : Fin n) : Integrable (fun p => D k i p * B i p) (ν.prod μ) :=
    (((hAk i).sub (hA2 i)).mono_measure hνV).integrable_mul ((hB i).mono_measure hνQ)
  -- the slice inequality at almost every time
  have hFneg : ∀ᵐ x ∂μ, ∀ r ∈ R, avg (η k) (zeroExt τ Ω F) (r, x) ≤ 0 := by
    rw [cylMeasure_eq] at hneg
    have hsw := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ)).quasiMeasurePreserving.ae hneg)
    filter_upwards [hsw, ae_restrict_mem ho] with x hx hxΩ r hr
    refine nonpos_of_mul_nonpos_right ?_ hk0
    rw [avg_zeroExt hk0 (by linarith [hr.1]) (hR hr).2 F hxΩ]
    refine setIntegral_nonpos_of_ae_restrict ?_
    have hsub : Ioo (r - η k) r ⊆ Ioo 0 τ := fun t ht =>
      ⟨by linarith [ht.1, hr.1], ht.2.trans (hR hr).2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hx, ae_restrict_mem measurableSet_Ioo]
      with t ht htr
    exact ht (show s₁ < t by linarith [htr.1, hr.1])
  have hsl {f : ℝ × E n → ℝ} (hf : MemLp f 2 (ν.prod μ)) :
      ∀ᵐ r ∂ν, MemLp (fun x => f (r, x)) 2 μ := memLp_slice hf
  have hslice : ∀ᵐ r ∂ν, Φ r - Φ (r - η k) ≤ -(η k * ∑ i, ∫ x in Ω, D k i (r, x) * B i (r, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsl (hFk.mono_measure hνV),
      eventually_all.mpr fun i => hsl ((hAk i).mono_measure hνV),
      eventually_all.mpr fun i => hsl ((hA2 i).mono_measure hνV),
      eventually_all.mpr fun i => hsl ((hB i).mono_measure hνQ),
      eventually_all.mpr fun i => hsl ((hZ.2.1 i).mono_measure hνQ),
      ae_mono (Measure.restrict_mono hR le_rfl) hZ.2.2,
      Measure.ae_ae_of_ae_prod (ae_mono hνQ ha)] with r hr hF' hA' hA0 hB' hZ1 hZ2 ha0
    have hstep := step_le h ho hw hA hF hk0 (by linarith [hr.1]) (hR hr).2 hF' hA'
      ⟨hcont.1 r (Ioo_subset_Icc_self (hR hr)), fun i => ⟨hZ1 i, hZ2 i⟩⟩
      (hFneg.mono fun x hx => hx r hr)
    refine hstep.trans (neg_le_neg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      hk0.le))
    refine integral_mono_ae (((hA' i).sub (hA0 i)).integrable_mul (hB' i))
      ((hA' i).integrable_mul (hB' i)) ?_
    filter_upwards [ha0, ae_restrict_mem ho] with x hx hxΩ
    have hAx : A i (r, x) = a r x * DZ i r x := indicator_of_mem (mk_mem_prod (hR hr) hxΩ) _
    have hS' : 0 ≤ deriv S (Z r x) := Real.smoothTransition.monotone.deriv_nonneg
    have h0 : 0 ≤ A i (r, x) * B i (r, x) := by
      rw [hAx, show a r x * DZ i r x * B i (r, x) =
        a r x * deriv S (Z r x) * (DZ i r x * DZ i r x) by simp only [B]; ring]
      exact mul_nonneg (mul_nonneg hx hS') (mul_self_nonneg _)
    change (avg (η k) (A i) (r, x) - A i (r, x)) * B i (r, x) ≤ avg (η k) (A i) (r, x) * B i (r, x)
    linarith
  have hΦi : Integrable (fun r => Φ r - Φ (r - η k)) ν := by
    refine Integrable.sub (hΦ.integrableOn_Icc.mono_set (hR.trans Ioo_subset_Icc_self)) ?_
    have hc : ContinuousOn (fun r => Φ (r - η k)) (Icc (s₁ + η k) (s₂ + η k)) :=
      hΦ.comp (continuous_sub_right (η k)).continuousOn fun r hr =>
        ⟨show 0 ≤ r - η k by linarith [hr.1], show r - η k ≤ τ by linarith [hr.2]⟩
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum : Integrable (fun r => ∑ i, ∫ x in Ω, D k i (r, x) * B i (r, x)) ν :=
    integrable_finsetSum _ fun i _ => (hDB i).integral_prod_left
  have hint := integral_mono_ae hΦi (hsum.const_mul (η k)).neg hslice
  have heq : (∫ r in R, (Φ r - Φ (r - η k))) ≤
      η k * ∑ i, (eLpNorm (D k i) 2 volume).toReal * (eLpNorm (B i) 2 (cylMeasure τ Ω)).toReal := by
    refine hint.trans ?_
    simp only [Pi.neg_apply]
    rw [integral_neg, integral_const_mul,
      integral_finsetSum _ fun i _ => (hDB i).integral_prod_left, ← mul_neg,
      ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hk0.le
    rw [← integral_prod _ (hDB i)]
    refine (neg_le_abs _).trans ((abs_integral_mul_le (((hAk i).sub (hA2 i)).mono_measure hνV)
      ((hB i).mono_measure hνQ)).trans ?_)
    exact mul_le_mul (ENNReal.toReal_mono ((hAk i).sub (hA2 i)).ne (eLpNorm_mono_measure _ hνV))
      (ENNReal.toReal_mono (hB i).ne (eLpNorm_mono_measure _ hνQ)) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg
  rw [inv_mul_le_iff₀ hk0]
  exact heq

/-! ### Comparison for affine functions of the unknown -/

private theorem isContL2_affine {τ : ℝ} [IsFiniteMeasure (volume.restrict Ω)] {u : ℝ → E n → ℝ}
    (hu : IsContL2 τ Ω u) {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β) :
    IsContL2 τ Ω fun t x => α t * u t x + β t := by
  refine ⟨fun t ht => ((hu.1 t ht).const_mul (α t)).add (memLp_const (β t)), fun s hs => ?_⟩
  have h1 : Tendsto (fun t => ‖α t‖ₑ * eLpNorm (u t - u s) 2 (volume.restrict Ω) +
      (‖α t - α s‖ₑ * eLpNorm (u s) 2 (volume.restrict Ω) +
        ‖β t - β s‖ₑ * eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)))
      (𝓝[Icc 0 τ] s) (𝓝 0) := by
    have hd {γ : ℝ → ℝ} (hγ : Continuous γ) (f : E n → ℝ) (hf : MemLp f 2 (volume.restrict Ω)) :
        Tendsto (fun t => ‖γ t - γ s‖ₑ * eLpNorm f 2 (volume.restrict Ω)) (𝓝[Icc 0 τ] s) (𝓝 0) := by
      have h : Tendsto (fun t => ‖γ t - γ s‖ₑ) (𝓝[Icc 0 τ] s) (𝓝 0) := by
        simpa using ((hγ.sub (continuous_const (y := γ s))).tendsto s).eNorm.mono_left
          nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h (.inr hf.ne)
    have h0 := ENNReal.Tendsto.mul ((hα.tendsto s).eNorm.mono_left nhdsWithin_le_nhds)
      (.inr ENNReal.zero_ne_top) (hu.2 s hs) (.inr eNorm_ne_top)
    simpa using h0.add ((hd hα _ (hu.1 s hs)).add (hd hβ _ (memLp_const 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : (fun x => α t * u t x + β t) - (fun x => α s * u s x + β s) =
      α t • (u t - u s) + ((α t - α s) • u s + (β t - β s) • fun _ => (1 : ℝ)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_const_smul_le) ?_)
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add eLpNorm_const_smul_le eLpNorm_const_smul_le)

public theorem isFiniteMeasure_cylMeasure (h : IsSmoothBoundedDomain Ω) (τ : ℝ) :
    IsFiniteMeasure (cylMeasure τ Ω) := by
  have := isFiniteMeasure_domain h
  rw [cylMeasure_eq]
  infer_instance

private theorem exists_bound_cylMeasure {τ : ℝ} {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ∃ C, ∀ᵐ p ∂cylMeasure τ Ω, ‖γ p.1‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
    hγ.continuousOn
  rw [cylMeasure_eq]
  exact ⟨C, Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => hC t (Ioo_subset_Icc_self ht))⟩

private theorem memLp_time_mul {τ : ℝ} {γ : ℝ → ℝ} (hγ : Continuous γ) {f : ℝ × E n → ℝ}
    (hf : MemLp f 2 (cylMeasure τ Ω)) : MemLp (fun p => γ p.1 * f p) 2 (cylMeasure τ Ω) := by
  obtain ⟨C, hC⟩ := exists_bound_cylMeasure (Ω := Ω) (τ := τ) hγ
  refine hf.of_le_mul ((hγ.comp continuous_fst).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (c := C) (hC.mono fun p hp => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private theorem memLp_time {τ : ℝ} [IsFiniteMeasure (cylMeasure τ Ω)] {γ : ℝ → ℝ}
    (hγ : Continuous γ) : MemLp (fun p : ℝ × E n => γ p.1) 2 (cylMeasure τ Ω) := by
  obtain ⟨C, hC⟩ := exists_bound_cylMeasure (Ω := Ω) (τ := τ) hγ
  exact MemLp.of_bound (hγ.comp continuous_fst).aestronglyMeasurable C hC

private theorem isL2H1_affine {τ : ℝ} (h : IsSmoothBoundedDomain Ω) {u : ℝ → E n → ℝ}
    {Du : Fin n → ℝ → E n → ℝ} (hu : IsL2H1 τ Ω u Du) (hc : IsContL2 τ Ω u) {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    IsL2H1 τ Ω (fun t x => α t * u t x + β t) fun i t x => α t * Du i t x := by
  have := isFiniteMeasure_domain h
  have := isFiniteMeasure_cylMeasure h τ
  refine ⟨(memLp_time_mul hα hu.1).add (memLp_time hβ), fun i => memLp_time_mul hα (hu.2.1 i), ?_⟩
  filter_upwards [hu.2.2, ae_restrict_mem measurableSet_Ioo] with t ht htτ i φ hφ
  have hφ1 : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous hφ.1 i).memLp_of_hasCompactSupport (partialDeriv_compact hφ.2.1 i)
  have h1 : Integrable (fun x => u t x * partialDeriv i φ x) (volume.restrict Ω) :=
    (hc.1 t (Ioo_subset_Icc_self htτ)).integrable_mul hφ1
  have h2 : Integrable (partialDeriv i φ) (volume.restrict Ω) := hφ1.integrable (by norm_num)
  simp only [add_mul, mul_assoc]
  rw [integral_add (h1.const_mul (α t)) (h2.const_mul (β t)), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_partialDeriv_eq_zero hφ i, ht i φ hφ]
  ring

-- if `u` solves the no-flux equation with source `F`, then `α u + β` solves it with source
-- `α F + α' u + β'`
private theorem isWeakEquation_affine {τ : ℝ} (h : IsSmoothBoundedDomain Ω) (hτ : 0 < τ)
    {a u F : ℝ → E n → ℝ} {Du : Fin n → ℝ → E n → ℝ} {u₀ : E n → ℝ}
    (hw : IsWeakEquation τ Ω a u Du u₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * Du i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) :
    IsWeakEquation τ Ω a (fun t x => α t * u t x + β t) (fun i t x => α t * Du i t x)
      (fun x => α 0 * u 0 x + β 0) (fun t x => α t * F t x + deriv α t * u t x + deriv β t)
      fun _ _ => 0 := by
  obtain ⟨hu, hc, -, hweak⟩ := hw
  have := isFiniteMeasure_domain h
  have := isFiniteMeasure_cylMeasure h τ
  refine ⟨isL2H1_affine h hu hc hα.continuous hβ.continuous,
    isContL2_affine hc hα.continuous hβ.continuous, ae_eq_rfl, fun θ hθ ζ Dζ ζΓ hζ hζΓ => ?_⟩
  simp only [mul_zero, zero_mul, integral_zero]
  have hαθ : IsTimeTest τ fun t => θ t * α t :=
    ⟨hθ.1.mul hα, hθ.2.1.mul_right, tsupport_mul_subset_left.trans hθ.2.2⟩
  have hβθ : IsTimeTest τ fun t => θ t * β t :=
    ⟨hθ.1.mul hβ, hθ.2.1.mul_right, tsupport_mul_subset_left.trans hθ.2.2⟩
  have hdα (t : ℝ) : deriv (fun t => θ t * α t) t = deriv θ t * α t + θ t * deriv α t :=
    deriv_fun_mul (hθ.1.differentiable (by simp) t) (hα.differentiable (by simp) t)
  have hdβ (t : ℝ) : deriv (fun t => θ t * β t) t = deriv θ t * β t + θ t * deriv β t :=
    deriv_fun_mul (hθ.1.differentiable (by simp) t) (hβ.differentiable (by simp) t)
  have h1 := hweak _ hαθ ζ Dζ ζΓ hζ hζΓ
  simp only [mul_zero, zero_mul, integral_zero] at h1
  -- the total time derivative of `θ β` integrates to zero
  have h2 : (∫ p, deriv (fun t => θ t * β t) p.1 * ζ p.2 ∂cylMeasure τ Ω) = 0 := by
    have h0 : (∫ t in Ioo 0 τ, deriv (fun t => θ t * β t) t) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le,
        intervalIntegral.integral_deriv_eq_sub (fun t _ => hβθ.1.differentiable (by simp) t)
          ((hβθ.1.continuous_deriv (by simp)).intervalIntegrable _ _),
        image_eq_zero_of_notMem_tsupport fun h => (hβθ.2.2 h).2.false,
        image_eq_zero_of_notMem_tsupport fun h => (hβθ.2.2 h).1.false, sub_zero]
    rw [cylMeasure_eq, integral_prod_mul (fun t => deriv (fun t => θ t * β t) t) ζ, h0, zero_mul]
  have hbdd {γ : ℝ → ℝ} (hγ : Continuous γ) (hγc : HasCompactSupport γ) {g : ℝ × E n → ℝ}
      (hg : Integrable g (cylMeasure τ Ω)) :
      Integrable (fun p => γ p.1 * g p) (cylMeasure τ Ω) := by
    obtain ⟨C, hC⟩ := hγ.bounded_above_of_compact_support hγc
    exact hg.bdd_mul (hγ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  have hs {w : E n → ℝ} (hw : MemLp w 2 (volume.restrict Ω)) :
      MemLp (fun p : ℝ × E n => w p.2) 2 (cylMeasure τ Ω) := by
    rw [cylMeasure_eq]
    exact hw.comp_snd _
  have hsum (p : ℝ × E n) : a p.1 p.2 * ∑ i, Du i p.1 p.2 * Dζ i p.2 =
      ∑ i, a p.1 p.2 * Du i p.1 p.2 * Dζ i p.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hG : Integrable (fun p : ℝ × E n => a p.1 p.2 * ∑ i, Du i p.1 p.2 * Dζ i p.2 -
      F p.1 p.2 * ζ p.2) (cylMeasure τ Ω) := by
    simp only [hsum]
    exact (integrable_finsetSum _ fun i _ => (hA i).integrable_mul (hs (hζ.2 i).1)).sub
      (hF.integrable_mul (hs hζ.1))
  have hI1 := (hbdd (hαθ.1.continuous_deriv (by simp)) hαθ.2.1.deriv
    (hu.1.integrable_mul (hs hζ.1))).neg.add (hbdd hαθ.1.continuous hαθ.2.1 hG)
  have hI2 := hbdd (hβθ.1.continuous_deriv (by simp)) hβθ.2.1.deriv
    ((hs hζ.1).integrable (by norm_num))
  rw [← sub_eq_zero.mpr (h1.trans h2.symm), ← integral_sub ?_ hI2]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h3 : ∑ i, α p.1 * Du i p.1 p.2 * Dζ i p.2 = α p.1 * ∑ i, Du i p.1 p.2 * Dζ i p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    simp only [hdα, hdβ, h3]
    ring
  · refine hI1.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, uncurry, mul_assoc]

-- if `α u + β ≤ 0` at time `s` and its source is nonpositive after `s`, then `α u + β ≤ 0` later
public theorem weak_comparison {τ : ℝ} (h : IsSmoothBoundedDomain Ω) {a u F : ℝ → E n → ℝ}
    {Du : Fin n → ℝ → E n → ℝ} {u₀ : E n → ℝ} (hw : IsWeakEquation τ Ω a u Du u₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * Du i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) (ha : ∀ᵐ p ∂cylMeasure τ Ω, 0 ≤ a p.1 p.2)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < τ) (hsrc : ∀ᵐ p ∂cylMeasure τ Ω, s < p.1 →
      α p.1 * F p.1 p.2 + deriv α p.1 * u p.1 p.2 + deriv β p.1 ≤ 0)
    (hinit : ∀ᵐ x ∂volume.restrict Ω, α s * u s x + β s ≤ 0) :
    ∀ᵐ x ∂volume.restrict Ω, α t * u t x + β t ≤ 0 := by
  have := isFiniteMeasure_domain h
  have := isFiniteMeasure_cylMeasure h τ
  have hw' := isWeakEquation_affine h (hs.trans_lt (hst.trans ht)) hw hA hF hα hβ
  have hE := energy_le h hw' (fun i => (memLp_time_mul hα.continuous (hA i)).ae_eq
      (ae_of_all _ fun p => mul_left_comm _ _ _))
    (((memLp_time_mul hα.continuous hF).add (memLp_time_mul (hα.continuous_deriv (by simp))
      hw.1.1)).add (memLp_time (hβ.continuous_deriv (by simp)))) ha hs hsrc hst ht
  have h0 : (∫ x in Ω, prim (α s * u s x + β s)) = 0 :=
    integral_eq_zero_of_ae (hinit.mono fun x hx => prim_of_nonpos hx)
  rw [h0] at hE
  have hi := integrable_prim (hw'.2.1.1 t ⟨(hs.trans_lt hst).le, ht.le⟩)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => prim_nonneg _) hi).mp
    (le_antisymm hE (integral_nonneg fun x => prim_nonneg _))
  filter_upwards [hz] with x hx
  exact not_lt.mp fun hpos => (prim_pos hpos).ne' hx

-- a property that holds almost everywhere on every slice holds almost everywhere on the cylinder
private theorem ae_cylMeasure_of_slices {τ : ℝ} {p : ℝ × E n → Prop}
    (hp : NullMeasurableSet {z | p z} (cylMeasure τ Ω))
    (h : ∀ t ∈ Ioo 0 τ, ∀ᵐ x ∂volume.restrict Ω, p (t, x)) : ∀ᵐ z ∂cylMeasure τ Ω, p z := by
  rw [cylMeasure_eq] at hp ⊢
  rw [ae_iff]
  refine (Measure.prod_apply₀ hp.compl).trans ?_
  rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using h t ht

/-! ### Weak solutions of the chemotherapy model -/

section Solution

variable {M : Model n} {δ₀ r₀ R₀ k₀ C τ : ℝ} {v : ℝ → E n → ℝ} {X : State n}

-- the state is measurable on the cylinder, with values in `[0, C]⁴` almost everywhere
public theorem ae_densities_mem (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hX : M.IsWeakSolution v τ X)
    (hC : X.BoundedBy M.Ω C) :
    AEMeasurable (fun z : ℝ × E n => X.densities z.1 z.2) (cylMeasure τ M.Ω) ∧
      ∀ᵐ z ∂cylMeasure τ M.Ω,
        z ∈ Ioo 0 τ ×ˢ M.Ω ∧ X.densities z.1 z.2 ∈ Icc 0 fun _ => C := by
  obtain ⟨hp, -, -, hN, hT, hI, hU⟩ := hX
  have hw : AEMeasurable (fun z : ℝ × E n => X.densities z.1 z.2) (cylMeasure τ M.Ω) := by
    refine AEMeasurable.of_eval fun i => ?_
    fin_cases i
    exacts [hN.1.1.aemeasurable, hT.1.1.aemeasurable, hI.1.1.aemeasurable, hU.1.1.aemeasurable]
  have hj (j : Fin 4) := (measurable_pi_apply j).comp_aemeasurable hw
  have h0 : ∀ᵐ z ∂cylMeasure τ M.Ω, ∀ j, 0 ≤ X.densities z.1 z.2 j := eventually_all.mpr fun j =>
    ae_cylMeasure_of_slices (nullMeasurableSet_le aemeasurable_const (hj j)) fun t ht =>
      (hp t (Ioo_subset_Icc_self ht)).mono fun x hx => hx j
  have h1 : ∀ᵐ z ∂cylMeasure τ M.Ω, ∀ j, X.densities z.1 z.2 j ≤ C := eventually_all.mpr fun j =>
    ae_cylMeasure_of_slices (nullMeasurableSet_le (hj j) aemeasurable_const) fun t ht =>
      (hC t ht.1.le).mono fun x hx => hx j
  refine ⟨hw, ?_⟩
  filter_upwards [h0, h1, ae_restrict_mem
    (measurableSet_Ioo.prod (smoothDomain_isOpen hM.domain).measurableSet)] with z hz hz' hm
  exact ⟨hm, hz, hz'⟩

-- the diffusivities are bounded along the solution
public theorem memLp_diffusivity_mul (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hX : M.IsWeakSolution v τ X)
    (hC : X.BoundedBy M.Ω C) (j : Fin 4) {D : ℝ × E n → ℝ} (hD : MemLp D 2 (cylMeasure τ M.Ω)) :
    MemLp (fun z => M.d j z.1 z.2 (X.densities z.1 z.2 j) * D z) 2 (cylMeasure τ M.Ω) := by
  obtain ⟨hw, hm⟩ := ae_densities_mem hM hX hC
  obtain ⟨Λ, hΛ⟩ := hM.d_bounded j τ C
  refine hD.of_le_mul (c := Λ) (((hM.d_measurable j).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk
      ((measurable_pi_apply j).comp_aemeasurable hw)))).aestronglyMeasurable.mul
        hD.aestronglyMeasurable) ?_
  filter_upwards [hm] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hΛ z.1 (Ioo_subset_Icc_self hz.1.1) z.2 hz.1.2 _
    ⟨hz.2.1 j, hz.2.2 j⟩).1 (norm_nonneg _)

-- a continuous function of a growth coefficient and the state is bounded along the solution
public theorem memLp_reaction (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hX : M.IsWeakSolution v τ X)
    (hC : X.BoundedBy M.Ω C) (i : Fin 3) {q : ℝ × (Fin 4 → ℝ) → ℝ} (hq : Measurable q)
    (hqc : ContinuousOn q (Icc 0 R₀ ×ˢ Icc 0 fun _ => C)) :
    MemLp (fun z : ℝ × E n => q (M.r i z.1 z.2 (X.densities z.1 z.2), X.densities z.1 z.2)) 2
      (cylMeasure τ M.Ω) := by
  obtain ⟨hw, hm⟩ := ae_densities_mem hM hX hC
  have := isFiniteMeasure_cylMeasure hM.domain τ
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hqc
  refine MemLp.of_bound (hq.comp_aemeasurable (((hM.r_measurable i).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hw))).prodMk hw)
      ).aestronglyMeasurable K ?_
  filter_upwards [hm] with z hz
  have h := hM.r_bounds.2 i z.1 hz.1.1.1.le z.2 hz.1.2 _ hz.2.1
  exact hK _ ⟨⟨hM.r_bounds.1.le.trans h.1, h.2⟩, hz.2⟩

end Solution

-- The proof does not use `hv`, `hvan`, `hβ`, `hs` or `hI₀`, which the wanted statement keeps.
set_option linter.unusedVariables false in
/-- **Exponential elimination of the tumour** (Morgan, Tang and Yin, Theorem 2.7). Let the model
`M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the immune source `s`
satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`, let
`‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let `s ≥ β` almost everywhere in `(0, τ) × Ω`
for every `τ`, with `β > 0`, and let `I₀ ≥ ι` almost everywhere in `Ω` for some `ι > 0`. Let
`X` be a global weak solution for `v` (`Model.IsGlobalWeakSolution`) whose densities are at most
a constant `C` at every time (`State.BoundedBy`). Let `γ` satisfy `I(t) ≥ γ` almost everywhere
in `Ω` for every `t ≥ t₁`, for some time `t₁`, and let `R₀ < c₂ γ`. Then there are constants
`C' > 0`, `κ > 0` and a time `τ₁` such that `‖T(t)‖_{L^∞(Ω)} ≤ C' e^{-κ t}` for every
`t ≥ τ₁`.

Here `R₀` is the upper bound of all growth coefficients in `Model.Hypotheses`, so the bound
`|r₂| ≤ R₀` of (H5) holds on every time window. With `γ_I = liminf_{t → ∞} inf_Ω I(t)`, the
condition is `R₀ < R_*` with the threshold `R_* = c₂ γ_I`, since the admissible `γ` are the
numbers below `γ_I` and possibly `γ_I` itself.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5),
Theorem 2.7 and (12). -/
public theorem tumour_exponential_decay {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C β : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (hβ : 0 < β)
    (hs : ∀ τ : ℝ, ∀ᵐ z ∂cylMeasure τ M.Ω, β ≤ M.s z.1 z.2)
    (hI₀ : ∃ ι : ℝ, 0 < ι ∧ ∀ᵐ x ∂volume.restrict M.Ω, ι ≤ M.init 2 x) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) {γ : ℝ}
    (hγ : ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict M.Ω, γ ≤ X.I t x)
    (hR : R₀ < M.rates.c₂ * γ) :
    ∃ C' κ τ₁ : ℝ, 0 < C' ∧ 0 < κ ∧ ∀ t, τ₁ ≤ t →
      eLpNorm (X.T t) ⊤ (volume.restrict M.Ω) ≤ ENNReal.ofReal (C' * Real.exp (-(κ * t))) := by
  obtain ⟨t₁, ht₁⟩ := hγ
  let κ := M.rates.c₂ * γ - R₀
  let s := max t₁ 0
  let K := max C 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨K * Real.exp (κ * s), κ, s + 1, by positivity, sub_pos.mpr hR, fun t ht => ?_⟩
  have hs₀ : 0 ≤ s := le_max_right _ _
  have hst : s < t := by linarith
  have hXt := hX (t + 1) (by linarith)
  obtain ⟨-, hm⟩ := ae_densities_mem hM hXt hC
  have hT := hXt.2.2.2.2.1
  have hα : ContDiff ℝ ∞ fun t => Real.exp (κ * t) := (contDiff_const.mul contDiff_id).exp
  have hd (r : ℝ) : deriv (fun t => Real.exp (κ * t)) r = Real.exp (κ * r) * κ := by
    simpa using ((hasDerivAt_id r).const_mul κ).exp.deriv
  have hF : MemLp (uncurry fun t x => M.reaction t x (X.densities t x) 1) 2
      (cylMeasure (t + 1) M.Ω) := by
    have hq : Continuous fun y : ℝ × (Fin 4 → ℝ) =>
        tumourRate M.rates y.1 (y.2 0) (y.2 1) (y.2 2) (y.2 3) := by
      unfold tumourRate
      fun_prop
    exact memLp_reaction hM hXt hC 1 hq.measurable hq.continuousOn
  have ha : ∀ᵐ z ∂cylMeasure (t + 1) M.Ω, 0 ≤ M.d 1 z.1 z.2 (X.T z.1 z.2) := by
    filter_upwards [hm] with z hz
    exact hM.d_ge.1.le.trans (hM.d_ge.2 1 z.1 hz.1.1.1.le z.2 hz.1.2 _ (hz.2.1 1))
  -- the immune density is at least `γ` almost everywhere on the part of the cylinder after `s`
  have hI : ∀ᵐ z ∂cylMeasure (t + 1) M.Ω, s < z.1 → γ ≤ X.I z.1 z.2 := by
    refine ae_cylMeasure_of_slices ?_ fun r _ => ?_
    · simp only [imp_iff_not_or, ofPred_or]
      exact (measurableSet_lt measurable_const measurable_fst).compl.nullMeasurableSet.union
        (nullMeasurableSet_le aemeasurable_const hXt.2.2.2.2.2.1.1.1.aemeasurable)
    · by_cases hr : s < r
      · exact (ht₁ r ((le_max_left _ _).trans hr.le)).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h => absurd h hr
  have hle := weak_comparison hM.domain hT
    (fun i => memLp_diffusivity_mul hM hXt hC 1 (hT.1.2.1 i)) hF ha hα
    (β := fun _ => -(K * Real.exp (κ * s))) contDiff_const hs₀ hst (lt_add_one t) ?_ ?_
  · have ht' : t ∈ Icc 0 (t + 1) := ⟨by linarith, by linarith⟩
    rw [eLpNorm_exponent_top (hT.2.1.1 t ht').aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hle, hXt.1 t ht'] with x hx hx0
    rw [Real.norm_of_nonneg (show 0 ≤ X.T t x from hx0 1), Real.exp_neg,
      le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
    linarith
  · filter_upwards [hm, hI] with z hz hzI hzs
    have hP := hM.rates_pos
    have hr := hM.r_bounds.2 1 z.1 hz.1.1.1.le z.2 hz.1.2 _ hz.2.1
    have h : M.reaction z.1 z.2 (X.densities z.1 z.2) 1 ≤ -κ * X.T z.1 z.2 :=
      tumourRate_le_neg_mul M.rates hP.b₂_pos.le hP.c₂_pos.le hP.c₃_pos.le hP.a₂_pos.le
        (hM.r_bounds.1.le.trans hr.1) hr.2 (hzI hzs) (hz.2.1 0) (hz.2.1 1) (hz.2.1 3)
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (κ * z.1)).le
    simp only [hd, deriv_const]
    linarith
  · filter_upwards [hC s hs₀] with x hx
    have h : X.T s x ≤ K := (hx 1).trans (le_max_left C 1)
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (κ * s)).le
    linarith

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
