/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianRecurrence
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Exit of Brownian motion from a bounded interval

The first contact with the complement of an open interval is attained on its boundary.
Truncate the exit time at an integer, then apply optional stopping to the linear and
quadratic Brownian martingales. The stopped positions stay in the closed interval, whereas
the stopped times increase to the exit time.
-/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory.BrownianExit

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

variable {Ω : Type*} [m : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private abbrev F (hm : ∀ t, Measurable (B t)) :=
  Filtration.natural B fun t ↦ (hm t).stronglyMeasurable
private abbrev sqTime (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := (B t ω) ^ 2 - t

private lemma harmonic (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Martingale B (F hm) P ∧ Martingale (sqTime B) (F hm) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB2 (t) := (hB.hasLaw_eval t).hasGaussianLaw.memLp_two
  have had := Filtration.stronglyAdapted_natural (fun t ↦ (hm t).stronglyMeasurable)
  have has (t) : StronglyMeasurable[F hm t] (sqTime B t) :=
    ((had t).pow 2).sub stronglyMeasurable_const
  suffices h : ∀ s t : ℝ≥0, s ≤ t → (P[B t | F hm s] =ᵐ[P] B s) ∧
      P[sqTime B t | F hm s] =ᵐ[P] sqTime B s from
    ⟨⟨had, fun {s t} hst ↦ (h s t hst).1⟩, ⟨has, fun {s t} hst ↦ (h s t hst).2⟩⟩
  intro s t hst
  let D := B t - B s
  have hi := hB.indep_natural hm s t hst
  have hdm : Measurable[MeasurableSpace.comap D inferInstance] D := comap_measurable _
  have hle : MeasurableSpace.comap D inferInstance ≤ m := ((hm t).sub (hm s)).comap_le
  have hD := (hB2 t).sub (hB2 s)
  have hE : ∫ ω, D ω ∂P = 0 := (hB.hasLaw_sub t s).integral_eq.trans integral_id_gaussianReal
  have hE2 : ∫ ω, (D ω) ^ 2 ∂P = (t : ℝ) - s := by
    rw [← variance_of_integral_eq_zero hD.aemeasurable hE, (hB.hasLaw_sub t s).variance_eq,
      variance_id_gaussianReal, coe_nndist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst))]
    rfl
  have hc := condExp_indep_eq hle ((F hm).le s) hdm.stronglyMeasurable hi
  have hc2 := condExp_indep_eq hle ((F hm).le s) (hdm.pow_const 2).stronglyMeasurable hi
  rw [hE] at hc; rw [hE2] at hc2
  have heq : B t = B s + D := by ext ω; simp [D]
  have hmul : Integrable (B s * D) P := (hB2 s).integrable_mul hD
  have hs : Integrable (sqTime B s) P := (hB2 s).integrable_sq.sub (integrable_const _)
  have hcross := condExp_mul_of_stronglyMeasurable_left (had s) hmul (hD.integrable one_le_two)
  let G := fun ω ↦ (D ω) ^ 2 - ((t : ℝ) - s)
  have hG : Integrable G P := hD.integrable_sq.sub (integrable_const _)
  have hlin : sqTime B t = sqTime B s + (B s * D + B s * D) + G := by
    funext ω; dsimp [sqTime, D, G]; ring
  constructor
  · rw [heq]
    refine (condExp_add ((hB2 s).integrable one_le_two) (hD.integrable one_le_two) _).trans ?_
    rw [condExp_of_stronglyMeasurable ((F hm).le s) (had s) ((hB2 s).integrable one_le_two)]
    filter_upwards [hc] with ω h
    change B s ω + P[D | F hm s] ω = B s ω; rw [h, add_zero]
  · rw [hlin]; filter_upwards [condExp_add (hs.add (hmul.add hmul)) hG (F hm s),
      condExp_add hs (hmul.add hmul) (F hm s), condExp_add hmul hmul (F hm s), hcross, hc, hc2,
      condExp_sub hD.integrable_sq (integrable_const ((t : ℝ) - s)) (F hm s)]
      with ω h1 h2 h3 h4 h5 h6 h7
    rw [condExp_of_stronglyMeasurable ((F hm).le s) (has s) hs] at h2
    rw [condExp_const ((F hm).le s)] at h7
    change P[G | F hm s] ω = _ at h7
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at *
    change P[fun x ↦ (B t x - B s x) ^ 2 | F hm s] ω = _ at h6
    rw [h1, h2, h3, h4, h5, h7, h6]; ring

private noncomputable abbrev exit (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) := hittingAfter B (Ioo a b)ᶜ 0

omit m in
private lemma hit_closed {X : ℝ≥0 → Ω → ℝ} {C : Set ℝ} (closed : IsClosed C) {ω : Ω}
    (hc : Continuous (X · ω)) (hex : ∃ t, X t ω ∈ C) :
    let T := hittingAfter X C 0 ω
    (T.untopA : WithTop ℝ≥0) = T ∧ X T.untopA ω ∈ C := by
  have he : ∃ j, 0 ≤ j ∧ X j ω ∈ C := hex.imp fun j hj ↦ ⟨zero_le, hj⟩
  simp only [hittingAfter_def, ite_eq_left he, zero_le, true_and]
  exact ⟨rfl, (closed.preimage hc).csInf_mem hex (OrderBot.bddBelow _)⟩

omit m in
private lemma boundary {a b : ℝ} {ω : Ω} (hc : Continuous (B · ω))
    (h0 : B 0 ω ∈ Ioo a b) (hex : ∃ t, B t ω ∉ Ioo a b) :
    let r := (exit B a b ω).untopA
    B r ω = a ∨ B r ω = b := by
  intro r
  obtain ⟨hr, hout⟩ := hit_closed isOpen_Ioo.isClosed_compl hc hex
  have before (j : ℝ≥0) (hj : j < r) : B j ω ∈ Ioo a b :=
    not_not.mp (notMem_of_lt_hittingAfter (u := B) (ω := ω) (s := (Ioo a b)ᶜ) (by
      change (j : WithTop ℝ≥0) < hittingAfter B (Ioo a b)ᶜ 0 ω
      rw [← hr]; exact_mod_cast hj) zero_le)
  have hle : a ≤ B r ω := by
    by_contra! h
    obtain ⟨j, hj, hv⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ r from zero_le) hc.continuousOn
      (show a ∈ Icc (B r ω) (B 0 ω) from ⟨h.le, h0.1.le⟩)
    have hj' : j < r := lt_of_le_of_ne hj.2 (fun he ↦ h.ne (he ▸ hv))
    exact (before j hj').1.ne hv.symm
  have hge : B r ω ≤ b := by
    by_contra! h
    obtain ⟨j, hj, hv⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ r from zero_le) hc.continuousOn
      (show b ∈ Icc (B 0 ω) (B r ω) from ⟨h0.2.le, h.le⟩)
    have hj' : j < r := lt_of_le_of_ne hj.2 (fun he ↦ h.ne (he ▸ hv).symm)
    exact (before j hj').2.ne hv
  change ¬ (a < B r ω ∧ B r ω < b) at hout; grind

private lemma stopping {a b : ℝ} (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime (F hm) (exit B a b) := by
  intro t
  let K := Icc (0 : ℝ≥0) t
  have : Nonempty K := ⟨⟨0, le_rfl, zero_le⟩⟩
  let f (j : K) (ω : Ω) := min (ENNReal.ofReal (B j ω - a)) (ENNReal.ofReal (b - B j ω))
  have hfc (ω) : Continuous (f · ω) := by
    have hh := (hc ω).comp (continuous_subtype_val (p := fun u : ℝ≥0 ↦ u ∈ K))
    exact (ENNReal.continuous_ofReal.comp (hh.sub continuous_const)).min
      (ENNReal.continuous_ofReal.comp (continuous_const.sub hh))
  have hfm (j : K) : Measurable[F hm t] (f j) := by
    have h := ((Filtration.stronglyAdapted_natural
      (fun s ↦ (hm s).stronglyMeasurable) j.val).measurable).mono
      ((F hm).mono j.2.2) le_rfl
    exact ((h.sub_const _).ennreal_ofReal).min ((measurable_const.sub h).ennreal_ofReal)
  have hf (j : K) (ω : Ω) : f j ω = 0 ↔ B j ω ∉ Ioo a b := by
    simp [f, min_eq_zero]; grind
  have hmeas : Measurable[F hm t] (⨅ j : K, f j) :=
    measurable_iInf_of_upperSemicontinuous hfm (fun ω ↦ (hfc ω).upperSemicontinuous)
  convert hmeas (measurableSet_singleton 0) using 1
  ext ω; simp only [mem_preimage, mem_singleton_iff, iInf_apply, mem_ofPred_eq]
  constructor
  · intro he
    have hex : ∃ s, B s ω ∈ (Ioo a b)ᶜ := by
      by_contra! miss
      have top : exit B a b ω = ⊤ := hittingAfter_eq_top_iff.mpr (fun j _ ↦ miss j)
      exact (ne_top_of_le_ne_top WithTop.coe_ne_top he) top
    obtain ⟨hr, hout⟩ := hit_closed isOpen_Ioo.isClosed_compl (hc ω) hex
    change hittingAfter B (Ioo a b)ᶜ 0 ω ≤ ↑t at he
    rw [← hr] at he
    let j : K := ⟨_, zero_le, WithTop.coe_le_coe.mp he⟩
    exact le_antisymm ((iInf_le _ j).trans ((hf j ω).2 hout).le) bot_le
  · intro he
    obtain ⟨j, _, hj⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := K)) (hfc ω).continuousOn
    have hz : f j ω = 0 := le_antisymm ((le_iInf (fun i ↦ hj (mem_univ i))).trans he.le) bot_le
    exact (hittingAfter_le_of_mem zero_le ((hf j ω).1 hz)).trans (WithTop.coe_le_coe.mpr j.2.2)

private lemma sampled {ℱ : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hm : Martingale M ℱ P) (hc : ∀ ω, Continuous (M · ω)) {τ : Ω → WithTop ℝ≥0}
    (hs : IsStoppingTime ℱ τ) (r : Ω → ℝ≥0) (hr : ∀ ω, (r ω : WithTop ℝ≥0) = τ ω) (n : ℕ) :
    (∫ ω, M (min (r ω) n) ω ∂P) = ∫ ω, M n ω ∂P := by
  have h := stoppedValue_ae_eq_condExp_of_le_of_continuous hm hc (hs.min_const n)
    (isStoppingTime_const ℱ n)
    (fun ω ↦ min_le_right _ _) (fun _ ↦ le_rfl)
  have he : stoppedValue M (fun ω ↦ min (τ ω) (↑(n : ℝ≥0) : WithTop ℝ≥0)) =
      fun ω ↦ M (min (r ω) n) ω := by
    funext ω; simp only [stoppedValue, ← hr, ← WithTop.coe_min]; rfl
  rw [he, stoppedValue_const] at h
  exact (integral_congr_ae h).trans (integral_condExp (hs.min_const n).measurableSpace_le)

private lemma regular (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (h0 : ∀ ω, B 0 ω = 0) (hex : ∀ ω, ∃ t, B t ω ∉ Ioo a b) :
    let τ := exit B a b
    let r (ω : Ω) := (τ ω).untopA
    let Y (ω : Ω) := B (r ω) ω
    Integrable (fun ω ↦ (r ω : ℝ)) P ∧ (∫ ω, (r ω : ℝ) ∂P) = -a * b ∧
      P.real {ω | Y ω = a} = b / (b - a) ∧ P.real {ω | Y ω = b} = -a / (b - a) := by
  intro τ r Y
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let t (n : ℕ) (ω : Ω) := min (r ω) (n : ℝ≥0)
  let X (n : ℕ) (ω : Ω) := B (t n ω) ω
  have hτ : IsStoppingTime (F hm) τ := stopping hm hc
  have hr (ω) : (r ω : WithTop ℝ≥0) = τ ω := (hit_closed isOpen_Ioo.isClosed_compl (hc ω) (hex ω)).1
  have hyr (ω) : Y ω = a ∨ Y ω = b := boundary (hc ω) (by rw [h0]; exact ⟨ha, hb⟩) (hex ω)
  have hrm : Measurable r := hτ.measurable'.untopA
  have htm (n) : Measurable (t n) := hrm.min measurable_const
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  have hXm (n) : Measurable (X n) := hj.comp ((htm n).prodMk measurable_id)
  have hYm : Measurable Y := hj.comp (hrm.prodMk measurable_id)
  let K := max (-a) b
  have hK (n ω) : ‖X n ω‖ ≤ K := by
    have hh : X n ω ∈ Icc a b := by
      by_cases he : t n ω = r ω
      · change B (t n ω) ω ∈ _; rw [he]; change Y ω ∈ Icc a b
        rcases hyr ω with hl | hu
        · rw [hl]; exact left_mem_Icc.2 (ha.trans hb).le
        · rw [hu]; exact right_mem_Icc.2 (ha.trans hb).le
      · have hlt : t n ω < r ω := lt_of_le_of_ne (min_le_left _ _) he
        have hu : ((t n ω : ℝ≥0) : WithTop ℝ≥0) < τ ω := (hr ω) ▸ WithTop.coe_lt_coe.mpr hlt
        exact Ioo_subset_Icc_self (not_not.mp (notMem_of_lt_hittingAfter (u := B)
          (k := t n ω) (n := 0) (ω := ω) (s := (Ioo a b)ᶜ) hu zero_le))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-a) b, hh.1], hh.2.trans (le_max_right _ _)⟩
  have hti (n) : Integrable (fun ω ↦ (t n ω : ℝ)) P := (integrable_const (n : ℝ)).mono'
    (NNReal.continuous_coe.measurable.comp (htm n)).aestronglyMeasurable
    (ae_of_all _ (fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (t n ω : ℝ) from (t n ω).2)]
      exact_mod_cast min_le_right (r ω) (n : ℝ≥0)))
  have h2bound (n ω) : ‖(X n ω) ^ 2‖ ≤ K ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK n ω) 2
  have hxi (n) : Integrable (fun ω ↦ (X n ω) ^ 2) P := (integrable_const (K ^ 2)).mono'
    ((hXm n).pow_const 2).aestronglyMeasurable (ae_of_all _ (h2bound n))
  obtain ⟨hM, hM2⟩ := harmonic hB hm
  have htend (ω) : ∀ᶠ n : ℕ in atTop, t n ω = r ω :=
    ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (r ω)).mono
      fun _ he ↦ min_eq_left he
  have hlim : Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦ (hXm n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ (hK n))
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr'
        ((htend ω).mono fun n he ↦ congrArg (B · ω) he.symm))
  have hmean : (∫ ω, Y ω ∂P) = 0 := by
    apply tendsto_nhds_unique hlim; apply tendsto_const_nhds.congr; intro n
    exact ((sampled hM hc hτ r hr n).trans (hB.integral_eval n)).symm
  have hcap (n : ℕ) : (∫ ω, (X n ω) ^ 2 ∂P) = ∫ ω, (t n ω : ℝ) ∂P := by
    have h := sampled hM2 (fun ω ↦ (hc ω |>.pow 2).sub NNReal.continuous_coe) hτ r hr n
    have he : (∫ ω, sqTime B n ω ∂P) = 0 := by
      simpa [sqTime, h0] using
        (hM2.setIntegral_eq (show (0 : ℝ≥0) ≤ n from zero_le) MeasurableSet.univ).symm
    rw [he] at h; change (∫ ω, (X n ω) ^ 2 - (t n ω : ℝ) ∂P) = 0 at h
    rwa [integral_sub (hxi n) (hti n), sub_eq_zero] at h
  have hlim2 : Tendsto (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (Y ω) ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K ^ 2)
      (fun n ↦ ((hXm n).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ (h2bound n)) (ae_of_all _ fun ω ↦
        tendsto_const_nhds.congr' ((htend ω).mono fun n he ↦
          congrArg (fun z ↦ (B z ω) ^ 2) he.symm))
  -- Identify the extended integral first, so the proof does not assume integrability of τ.
  have hmct := lintegral_tendsto_of_tendsto_of_monotone
    (μ := P) (fun n ↦ (NNReal.continuous_coe.measurable.comp (htm n)).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun ω i j hij ↦ ENNReal.ofReal_le_ofReal (by
      change ((t i ω : ℝ≥0) : ℝ) ≤ t j ω; dsimp [t]; gcongr))
    (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ((htend ω).mono fun n he ↦
      congrArg (fun z : ℝ≥0 ↦ ENNReal.ofReal (z : ℝ)) he.symm))
  have hmass : (∫⁻ ω, ENNReal.ofReal (r ω : ℝ) ∂P) = ENNReal.ofReal (∫ ω, (Y ω) ^ 2 ∂P) := by
    apply tendsto_nhds_unique hmct
    apply (ENNReal.tendsto_ofReal hlim2).congr; intro n
    rw [hcap, ofReal_integral_eq_lintegral_ofReal (hti n) (ae_of_all _ fun ω ↦ (t n ω).2)]; rfl
  have hri : Integrable (fun ω ↦ (r ω : ℝ)) P :=
    ⟨(NNReal.continuous_coe.measurable.comp hrm).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (r ω).2)).2 (hmass ▸ ENNReal.ofReal_lt_top)⟩
  have htime : (∫ ω, (r ω : ℝ) ∂P) = ∫ ω, (Y ω) ^ 2 ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hri (ae_of_all _ fun ω ↦ (r ω).2)] at hmass
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun ω ↦ NNReal.coe_nonneg (r ω)))
      (integral_nonneg (fun ω ↦ sq_nonneg (Y ω)))).1 hmass
  let L := {ω | Y ω = a}
  have hL : MeasurableSet L := measurableSet_eq_fun hYm measurable_const
  have hh (f : ℝ → ℝ) : (∫ ω, f (Y ω) ∂P) = P.real L * f a + (1 - P.real L) * f b := by
    classical
    have he : (fun ω ↦ f (Y ω)) = L.piecewise (fun _ ↦ f a) (fun _ ↦ f b) := by
      ext ω; by_cases h : ω ∈ L
      · simp [h, show Y ω = a from h]
      · simp [h, (hyr ω).resolve_left h]
    rw [he, integral_piecewise hL integrableOn_const integrableOn_const,
      setIntegral_const, setIntegral_const,
      measureReal_compl hL, probReal_univ]; rfl
  have hl : P.real L = b / (b - a) := by
    have h := hh id; simp only [id_eq, hmean] at h
    apply (eq_div_iff (by linarith : b - a ≠ 0)).2; linarith
  refine ⟨hri, htime.trans ?_, hl, ?_⟩
  · rw [hh (·^2), hl]; field_simp [show b - a ≠ 0 by linarith]; ring
  · have he : {ω | Y ω = b} = Lᶜ := by
      ext ω; change (Y ω = b) ↔ Y ω ≠ a
      rcases hyr ω with h | h <;> rw [h] <;> simp [ne_of_lt (ha.trans hb), ne_of_gt (ha.trans hb)]
    rw [he, measureReal_compl hL, probReal_univ, hl]; field_simp [show b - a ≠ 0 by linarith]; ring

private lemma version (hB : IsBrownianReal B P) {b : ℝ} (hb : 0 < b) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P ∧ (∀ t, Measurable (W t)) ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ ω, W 0 ω = 0) ∧ (∀ ω, ∃ t, W t ω = b) ∧
      ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
  classical
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- Use a measurable continuous version, then remove the exceptional paths simultaneously.
  let C (t : ℝ≥0) := (hB.aemeasurable t).mk (B t)
  have hC := hB.toIsPreBrownianReal.congr (fun t ↦ (hB.aemeasurable t).ae_eq_mk)
  obtain ⟨W, hm, hc, hW, hBM⟩ := hC.exists_isBrownianReal_modification
    (fun t ↦ (hB.aemeasurable t).measurable_mk)
  have he (t) : W t =ᵐ[P] B t := (hW t).trans (hB.aemeasurable t).ae_eq_mk.symm
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
    filter_upwards [hB.cont, ae_all_iff.2 (fun n : ℕ ↦ he (d n))] with ω hw heq t
    exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer (hc ω) hw (funext heq)) t
  have good := hBM.eval_zero_ae_eq_zero.and (hBM.ae_exists_eq.mono fun ω h ↦ h b)
  obtain ⟨s, hs, hsm, hsc⟩ := good.exists_measurable_mem
  let Z (t : ℝ≥0) := s.piecewise (W t) (fun _ ↦ (t : ℝ))
  have hz : ∀ᵐ ω ∂P, ∀ t, Z t ω = W t ω :=
    (show ∀ᵐ ω ∂P, ω ∈ s from hs).mono fun ω hω t ↦ s.piecewise_eq_of_mem _ _ hω
  have hzc (ω) : Continuous (Z · ω) := by
    by_cases h : ω ∈ s
    · simpa only [Z, s.piecewise_eq_of_mem _ _ h] using hc ω
    · simpa only [Z, s.piecewise_eq_of_notMem _ _ h] using NNReal.continuous_coe
  refine ⟨Z, ⟨hBM.toIsPreBrownianReal.congr (fun t ↦ hz.mono fun _ h ↦ (h t).symm),
    ae_of_all _ hzc⟩,
    fun t ↦ (hm t).piecewise hsm measurable_const, hzc, ?_, ?_, ?_⟩
  · intro ω; by_cases h : ω ∈ s
    · simpa only [Z, s.piecewise_eq_of_mem _ _ h] using (hsc ω h).1
    · simp [Z, h]
  · intro ω; by_cases h : ω ∈ s
    · simpa only [Z, s.piecewise_eq_of_mem _ _ h] using (hsc ω h).2
    · exact ⟨b.toNNReal, by simp [Z, h, Real.coe_toNNReal _ hb.le]⟩
  · filter_upwards [hall, hz] with ω he h t; exact (h t).trans (he t)

private lemma zero_start (hB : IsBrownianReal B P) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    let τ := exit B a b
    let r (ω : Ω) := (τ ω).untopA
    let Y (ω : Ω) := B (r ω) ω
    (∀ᵐ ω ∂P, τ ω ≠ ⊤ ∧ (Y ω = a ∨ Y ω = b)) ∧
      Integrable (fun ω ↦ (r ω : ℝ)) P ∧ (∫ ω, (r ω : ℝ) ∂P) = -a * b ∧
      P.real {ω | Y ω = a} = b / (b - a) ∧ P.real {ω | Y ω = b} = -a / (b - a) := by
  intro τ r Y
  obtain ⟨W, hW, hm, hc, h0, hhit, he⟩ := version hB hb
  have hex (ω) : ∃ t, W t ω ∉ Ioo a b := (hhit ω).imp fun t ht ↦ by simp [ht]
  let R (ω : Ω) := (exit W a b ω).untopA
  have ht : exit W a b =ᵐ[P] τ := by
    filter_upwards [he] with ω hw
    exact congrArg (fun f : ℝ≥0 → ℝ ↦ exit (fun t (_ : Unit) ↦ f t) a b ()) (funext hw)
  have hr : (fun ω ↦ (R ω : ℝ)) =ᵐ[P] fun ω ↦ (r ω : ℝ) :=
    ht.mono fun ω hw ↦ congrArg (fun t : WithTop ℝ≥0 ↦ ((t.untopA : ℝ≥0) : ℝ)) hw
  have hy : (fun ω ↦ W (R ω) ω) =ᵐ[P] Y := ht.and he |>.mono fun ω ⟨ht', hw⟩ ↦
    (hw _).trans (congrArg (fun t : WithTop ℝ≥0 ↦ B t.untopA ω) ht')
  obtain ⟨hi, hav, hl, hu⟩ := regular hW hm hc ha hb h0 hex
  refine ⟨?_, hi.congr hr, (integral_congr_ae hr).symm.trans hav, ?_, ?_⟩
  · filter_upwards [ht, hy] with ω hτ hY
    rw [← hτ, ← hY]; refine ⟨?_, ?_⟩
    · intro hh
      exact WithTop.coe_ne_top ((hit_closed isOpen_Ioo.isClosed_compl (hc ω) (hex ω)).1.trans hh)
    · exact boundary (hc ω) (by rw [h0]; exact ⟨ha, hb⟩) (hex ω)
  · refine Eq.trans (measureReal_congr ?_) hl
    filter_upwards [hy] with ω h; change Y ω = a ↔ W (R ω) ω = a; rw [h]
  · refine Eq.trans (measureReal_congr ?_) hu
    filter_upwards [hy] with ω h; change Y ω = b ↔ W (R ω) ω = b; rw [h]

/-- **Brownian interval exit probabilities and mean exit time.** For $a<x<b$, let $\tau$ be
the first exit of $x+B$ from $(a,b)$. Almost surely it is finite and the exit position is an
endpoint. The lower and upper exit probabilities are $(b-x)/(b-a)$ and $(x-a)/(b-a)$, and
$\tau$ is integrable with mean $(x-a)(b-x)$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[§7.5, Theorems 7.5.3 and 7.5.5, pp. 376–377](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=384).
Theorem 7.5.3 gives the lower-first probability for an interior start, and its proof uses the
almost surely finite minimum of the two hitting times. Its identification with exit from the
open interval follows here by path continuity; the upper probability follows by complementation.
Theorem 7.5.5 states the mean for a start at zero; the translated mean is proved here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.interval_exit (hB : IsBrownianReal B P)
    {a x b : ℝ} (ha : a < x) (hb : x < b) :
    let X (t : ℝ≥0) (ω : Ω) := x + B t ω
    let τ := hittingAfter X (Ioo a b)ᶜ 0
    let r (ω : Ω) := (τ ω).untopA
    let Y (ω : Ω) := X (r ω) ω
    (∀ᵐ ω ∂P, τ ω ≠ ⊤ ∧ (Y ω = a ∨ Y ω = b)) ∧
      Integrable (fun ω ↦ (r ω : ℝ)) P ∧ (∫ ω, (r ω : ℝ) ∂P) = (x - a) * (b - x) ∧
      P.real {ω | Y ω = a} = (b - x) / (b - a) ∧ P.real {ω | Y ω = b} = (x - a) / (b - a) := by
  intro X τ r Y
  let σ := exit B (a - x) (b - x)
  have he (t : ℝ≥0) (ω : Ω) : X t ω ∈ (Ioo a b)ᶜ ↔ B t ω ∈ (Ioo (a - x) (b - x))ᶜ := by
    change ¬ (a < x + B t ω ∧ x + B t ω < b) ↔ ¬ (a - x < B t ω ∧ B t ω < b - x)
    constructor <;> grind
  have ht : τ = σ := by
    classical
    funext ω
    let hit (f : ℝ≥0 → Prop) : WithTop ℝ≥0 :=
      if ∃ j, 0 ≤ j ∧ f j then ↑(sInf {i | 0 ≤ i ∧ f i}) else ⊤
    exact congrArg hit (funext fun t ↦ propext (he t ω))
  obtain ⟨hf, hi, hm, hl, hu⟩ := zero_start hB (sub_neg.2 ha) (sub_pos.2 hb)
  have hy (ω : Ω) : Y ω = x + B (σ ω).untopA ω := by dsimp only [Y, r, X]; rw [ht]
  have hside (z : ℝ) : {ω | Y ω = z} = {ω | B (σ ω).untopA ω = z - x} := by
    ext ω; simp only [mem_ofPred_eq, hy]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf] with ω h; rw [ht, hy]; refine ⟨h.1, ?_⟩
    rcases h.2 with h | h <;> change B (σ ω).untopA ω = _ at h <;> rw [h] <;> simp
  · change Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P; rw [ht]; exact hi
  · change (∫ ω, ((τ ω).untopA : ℝ) ∂P) = _; rw [ht]; convert hm using 1; ring
  · rw [hside]; exact hl.trans (by congr 1; ring)
  · rw [hside]; exact hu.trans (by congr 1 <;> ring)

/-- **Which endpoint Brownian motion hits first.** For $a<x<b$, the exit time from $(a,b)$
of Brownian motion started at $x$ is almost surely the smaller of its first hitting times
$T_a,T_b$. The probabilities of $T_a<T_b$ and $T_b<T_a$ are $(b-x)/(b-a)$ and $(x-a)/(b-a)$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[§7.5, Theorem 7.5.3 and its proof, p. 376](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=384),
for the lower-first probability and almost sure finiteness of the minimum of the two hitting
times. The identity of that minimum with exit from the open interval is proved here by path
continuity; the upper-first probability follows by complementation. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.interval_first_passage
    (hB : IsBrownianReal B P)
    {a x b : ℝ} (ha : a < x) (hb : x < b) :
    let X (t : ℝ≥0) (ω : Ω) := x + B t ω
    let A := hittingAfter X {a} 0
    let U := hittingAfter X {b} 0
    let τ := hittingAfter X (Ioo a b)ᶜ 0
    (∀ᵐ ω ∂P, τ ω = min (A ω) (U ω)) ∧
      P.real {ω | A ω < U ω} = (b - x) / (b - a) ∧ P.real {ω | U ω < A ω} = (x - a) / (b - a) := by
  intro X A U τ
  let Y (ω : Ω) := X (τ ω).untopA ω
  obtain ⟨hf, _, _, hl, hu⟩ := hB.interval_exit ha hb
  have he : ∀ᵐ ω ∂P, τ ω = min (A ω) (U ω) ∧ (A ω < U ω ↔ Y ω = a) ∧ (U ω < A ω ↔ Y ω = b) := by
    filter_upwards [hf, hB.cont, hB.ae_exists_eq] with ω hω hc hex
    have hxc : Continuous (X · ω) := continuous_const.add hc
    have hits (z : ℝ) : ∃ t, X t ω = z := by
      obtain ⟨t, ht⟩ := hex (z - x); exact ⟨t, by dsimp [X]; linarith⟩
    obtain ⟨hA, hvalA⟩ := hit_closed ((isClosed_singleton : IsClosed ({a} : Set ℝ))) hxc (hits a)
    obtain ⟨hU, hvalU⟩ := hit_closed ((isClosed_singleton : IsClosed ({b} : Set ℝ))) hxc (hits b)
    change X (A ω).untopA ω = a at hvalA; change X (U ω).untopA ω = b at hvalU
    change ((A ω).untopA : WithTop ℝ≥0) = A ω at hA
    change ((U ω).untopA : WithTop ℝ≥0) = U ω at hU
    have hne : A ω ≠ U ω := by intro h; rw [h, hvalU] at hvalA; linarith
    have hleA : τ ω ≤ A ω := hittingAfter_apply_anti X 0 ω (by simp)
    have hleU : τ ω ≤ U ω := hittingAfter_apply_anti X 0 ω (by simp)
    have ht : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      rw [WithTop.untopA_eq_untop hω.1, WithTop.coe_untop]
    rcases hω.2 with h | h
    · change Y ω = a at h
      have ha' : A ω = τ ω := le_antisymm (ht ▸ hittingAfter_le_of_mem zero_le
        (show X (τ ω).untopA ω ∈ ({a} : Set ℝ) from h)) hleA
      have hlt := lt_of_le_of_ne (ha'.symm ▸ hleU) hne
      rw [min_eq_left hlt.le]
      exact ⟨ha'.symm, iff_of_true hlt h, iff_of_false hlt.not_gt (by rw [h]; linarith)⟩
    · change Y ω = b at h
      have hu' : U ω = τ ω := le_antisymm (ht ▸ hittingAfter_le_of_mem zero_le
        (show X (τ ω).untopA ω ∈ ({b} : Set ℝ) from h)) hleU
      have hlt := lt_of_le_of_ne (hu'.symm ▸ hleA) hne.symm
      rw [min_eq_right hlt.le]
      exact ⟨hu'.symm, iff_of_false hlt.not_gt (by rw [h]; linarith), iff_of_true hlt h⟩
  exact ⟨he.mono fun _ h ↦ h.1, (measureReal_congr (he.mono fun _ h ↦ h.2.1)).trans hl,
    (measureReal_congr (he.mono fun _ h ↦ h.2.2)).trans hu⟩

end ProbabilityTheory.BrownianExit
