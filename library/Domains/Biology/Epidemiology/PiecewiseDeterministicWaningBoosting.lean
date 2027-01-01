/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Piecewise-deterministic waning and boosting

The exposure clock does not depend on the initial immune level. Generation measures restrict its
path law to events with exactly the specified exposure count. At a deterministic observation age,
we condition on the count and peel off the completed waits. Memorylessness of the unfinished
wait gives the age-independent joint law; the renewal equation instead splits on the first wait.

The integral coordinate uses the change of variables for an antitone differentiable orbit;
the waning rate need not be continuous.
-/

@[expose] public section

namespace WantedExt.Biology.PiecewiseDeterministicWaningBoostingWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Positive immune levels, with their inherited Borel measurable space. -/
abbrev ImmuneLevel := {y : ℝ // 0 < y}

/-- Real sequences, read as the interarrival times of the exposure clock; `exposureLaw` makes
them independent exponential waits. -/
abbrev ExposureNoise := ℕ → ℝ

/-- The exogenous exposure law: independent exponential waits of constant rate `Λ > 0`.
The definition is totalized at other rates by Mathlib's exponential measure. -/
noncomputable def exposureLaw (Λ : ℝ≥0) : Measure ExposureNoise :=
  Measure.infinitePi (fun _ : ℕ => expMeasure (Λ : ℝ))

/-- Lift the boost to positive states using its strict increase above the current level. -/
def boost (f : ℝ → ℝ) (hf : ∀ y, 0 < y → y < f y) (y : ImmuneLevel) : ImmuneLevel :=
  ⟨f y, lt_trans y.property (hf y y.property)⟩

/-- The integral time coordinate for waning, based at the threshold `y_c`. -/
noncomputable def timeCoordinate (g : ℝ → ℝ) (y_c y : ImmuneLevel) : ℝ :=
  ∫ η in (y_c : ℝ)..(y : ℝ), (g η)⁻¹

/-- State immediately after the `n`-th exposure; index `0` is the initial state.
The recursion follows the waning flow for each wait and then applies the boost. -/
def postExposure (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (y : ImmuneLevel) (ω : ExposureNoise) : ℕ → ImmuneLevel
  | 0 => y
  | n + 1 => F (π (ω n) (postExposure π F y ω n))

/-- Immune trajectory driven by the exposure count. Between arrivals it follows the waning
flow from the last post-exposure state. `PoissonProcess.count` (MathlibExt) returns `0` on
infinite arrival sets; this supplies a totalized value on the explosion event. -/
noncomputable def immunePath (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) (ω : ExposureNoise) : ImmuneLevel :=
  let n := PoissonProcess.count (fun i ω => ω i) t ω
  π ((t : ℝ) - PoissonProcess.arrivalTime (fun i ω => ω i) n ω)
    (postExposure π F y ω n)

/-- The trajectory law restricted to paths with exactly `k` exposures by time `t`. -/
noncomputable def generation (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel) :
    Measure ImmuneLevel :=
  Measure.map (immunePath π F t y)
    ((exposureLaw Λ).restrict {ω | PoissonProcess.count (fun i ω => ω i) t ω = k})

/-- No-exposure measure: the surviving exponential clock times the waned point mass. -/
noncomputable def noExposure (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) : Measure ImmuneLevel :=
  ENNReal.ofReal (Real.exp (-(Λ : ℝ) * t)) • Measure.dirac (π (t : ℝ) y)

/-- Joint law of the first exposure time and the immune state immediately after boosting.
Its cumulative state marginal on `[0,t]` is the page's kernel `B¹_t`. -/
noncomputable def firstExposure (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (y : ImmuneLevel) : Measure (ℝ × ImmuneLevel) :=
  Measure.map (fun s => (s, F (π s y))) (expMeasure (Λ : ℝ))

/-- Cumulative first-exposure measure, recording the state just after the boost. -/
noncomputable def firstExposureCumulative (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (t : ℝ≥0) (y : ImmuneLevel) : Measure ImmuneLevel :=
  Measure.map Prod.snd ((firstExposure Λ π F y).restrict (Icc 0 (t : ℝ) ×ˢ univ))

/-- Renewal convolution `(Φ ⊗ Ψ)_t(y, Γ) = ∫_{[0,t] × (0,∞)} Ψ_{t-s}(z, Γ) Φ_{ds}(y, dz)` of a
time-state measure `Φ y` and a family of state measures `Ψ s z`. On the integration domain,
`toNNReal` represents precisely the remaining time `t-s`. -/
noncomputable def renewalConvolution (Φ : ImmuneLevel → Measure (ℝ × ImmuneLevel))
    (Ψ : ℝ≥0 → ImmuneLevel → Measure ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel) : ℝ≥0∞ :=
  ∫⁻ sz in Icc 0 (t : ℝ) ×ˢ univ, Ψ ((t : ℝ) - sz.1).toNNReal sz.2 Γ ∂Φ y

section TimeCoordinate

private theorem orbit_surjective (π : Flow ℝ ImmuneLevel) (y : ImmuneLevel)
    (hf : Tendsto (fun t => (π t y : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun t => (π t y : ℝ)) atBot atTop) :
    Function.Surjective (fun t : ℝ => π t y) := by
  intro z
  obtain ⟨a, ha⟩ := (hb.eventually_gt_atTop (z : ℝ)).exists
  obtain ⟨b, hb'⟩ := (hf.eventually (gt_mem_nhds z.property)).exists
  have hc : Continuous (fun t : ℝ => (π t y : ℝ)) :=
    continuous_subtype_val.comp (π.continuous continuous_id continuous_const)
  obtain ⟨t, ht⟩ := intermediate_value_univ b a hc
    (show (z : ℝ) ∈ Icc (π b y : ℝ) (π a y : ℝ) from ⟨hb'.le, ha.le⟩)
  exact ⟨t, Subtype.ext ht⟩

private theorem timeCoordinate_orbit (π : Flow ℝ ImmuneLevel) (g : ℝ → ℝ)
    (y : ImmuneLevel) (hg : ∀ x, 0 < x → g x < 0)
    (hπ : ∀ t, HasDerivAt (fun s => (π s y : ℝ)) (g (π t y)) t) (t : ℝ) :
    timeCoordinate g y (π t y) = t := by
  let P (s : ℝ) := (π s y : ℝ)
  have hneg (s : ℝ) : g (P s) < 0 := hg _ (π s y).property
  have hder (s : ℝ) : HasDerivAt P (g (P s)) s := hπ s
  have hc : Continuous P :=
    continuous_subtype_val.comp (π.continuous continuous_id continuous_const)
  have hm : StrictAnti P := strictAnti_of_deriv_neg fun s => (hder s).deriv.symm ▸ hneg s
  have hchange (a b : ℝ) (hab : a ≤ b) :
      (∫ x in P a..P b, (g x)⁻¹) = b - a := by
    have h := integral_Icc_deriv_smul_of_deriv_nonpos (g := fun x : ℝ => (g x)⁻¹)
      hc.continuousOn (fun x _ => hder x) (fun x _ => (hneg x).le) hab
    have hp (s : ℝ) : g (P s) • (g (P s))⁻¹ = (1 : ℝ) := by
      rw [smul_eq_mul, mul_inv_cancel₀ (hneg s).ne]
    simp_rw [hp] at h
    rw [intervalIntegral.integral_of_ge (hm.antitone hab), ← integral_Icc_eq_integral_Ioc, ← h]
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc, smul_eq_mul,
      mul_one, max_eq_left (sub_nonneg.mpr hab)]
  have h0 : P 0 = y := congrArg Subtype.val (π.map_zero_apply y)
  unfold timeCoordinate
  by_cases ht : 0 ≤ t
  · simpa only [h0, sub_zero, P] using hchange 0 t ht
  · have he := hchange t 0 (le_of_not_ge ht)
    rw [intervalIntegral.integral_symm, ← h0, he, zero_sub, neg_neg]

private theorem timeCoordinate_translation (π : Flow ℝ ImmuneLevel) (g : ℝ → ℝ)
    (y_c : ImmuneLevel) (hg : ∀ x, 0 < x → g x < 0)
    (hπ : ∀ (t : ℝ) (y : ImmuneLevel), HasDerivAt (fun s => (π s y : ℝ)) (g (π t y)) t)
    (hf : ∀ y, Tendsto (fun t => (π t y : ℝ)) atTop (𝓝 0))
    (hb : ∀ y, Tendsto (fun t => (π t y : ℝ)) atBot atTop) :
    Function.Bijective (timeCoordinate g y_c) ∧
      ∀ (t : ℝ) (y : ImmuneLevel),
        π t y = Function.invFun (timeCoordinate g y_c) (t + timeCoordinate g y_c y) := by
  have hor := orbit_surjective π y_c (hf y_c) (hb y_c)
  have hid := timeCoordinate_orbit π g y_c hg (fun t => hπ t y_c)
  have hinj : Function.Injective (timeCoordinate g y_c) := by
    intro x y he
    obtain ⟨a, rfl⟩ := hor x
    obtain ⟨b, rfl⟩ := hor y
    rw [hid, hid] at he
    rw [he]
  refine ⟨⟨hinj, fun t => ⟨π t y_c, hid t⟩⟩, ?_⟩
  intro t y
  obtain ⟨s, rfl⟩ := hor y
  rw [← π.map_add, hid]
  exact ((Function.leftInverse_invFun hinj) (π (t + s) y_c)).symm.trans
    (congrArg (Function.invFun (timeCoordinate g y_c)) (hid (t + s)))

end TimeCoordinate

section PathLaw

open PoissonProcess (seqCons)

-- Keep the counting construction opaque during measurability elaboration.
attribute [local irreducible] PoissonProcess.count immunePath

private theorem measurable_arrivalTime (n : ℕ) :
    Measurable (PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) n) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private theorem measurable_count :
    Measurable (fun p : ℝ≥0 × ExposureNoise =>
      PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) p.1 p.2) := by
  unfold PoissonProcess.count
  apply measurable_ncard.comp
  apply Measurable.of_mem
  intro n
  apply measurableSet_setOfPred.mp
  exact measurableSet_le ((measurable_arrivalTime (n + 1)).comp measurable_snd)
    (measurable_subtype_coe.comp measurable_fst)

private theorem continuous_boost {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (hb) :
    Continuous (boost f hb) :=
  (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _

private theorem measurable_postExposure (π : Flow ℝ ImmuneLevel) {F : ImmuneLevel → ImmuneLevel}
    (hF : Measurable F) (n : ℕ) :
    Measurable (fun p : ImmuneLevel × ExposureNoise => postExposure π F p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact hF.comp (π.cont'.measurable.comp
      (((measurable_pi_apply n).comp measurable_snd).prodMk ih))

private theorem measurable_immunePath (π : Flow ℝ ImmuneLevel) {F : ImmuneLevel → ImmuneLevel}
    (hF : Measurable F) :
    Measurable (fun p : (ℝ≥0 × ImmuneLevel) × ExposureNoise => immunePath π F p.1.1 p.1.2 p.2) := by
  have hc : Measurable (fun p : (ℝ≥0 × ImmuneLevel) × ExposureNoise =>
      PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) p.1.1 p.2) := by
    have h : Measurable (fun p : (ℝ≥0 × ImmuneLevel) × ExposureNoise => (p.1.1, p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact measurable_count.comp h
  have hm (n : ℕ) : Measurable (fun p : (ℝ≥0 × ImmuneLevel) × ExposureNoise =>
      π ((p.1.1 : ℝ) - PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) n p.2)
        (postExposure π F p.1.2 p.2 n)) :=
    π.cont'.measurable.comp
      (((measurable_subtype_coe.comp measurable_fst.fst).sub
        ((measurable_arrivalTime n).comp measurable_snd)).prodMk
        ((measurable_postExposure π hF n).comp (measurable_fst.snd.prodMk measurable_snd)))
  let Z (p : ((ℝ≥0 × ImmuneLevel) × ExposureNoise) × ℕ) : ImmuneLevel :=
    π ((p.1.1.1 : ℝ) - PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) p.2 p.1.2)
      (postExposure π F p.1.1.2 p.1.2 p.2)
  have hZ : Measurable Z := measurable_from_prod_countable_left (f := Z) hm
  unfold immunePath
  exact hZ.comp (measurable_id.prodMk hc)

private theorem measurable_immunePath_fixed (π : Flow ℝ ImmuneLevel)
    {F : ImmuneLevel → ImmuneLevel} (hF : Measurable F) (t : ℝ≥0) :
    Measurable (fun p : ImmuneLevel × ExposureNoise => immunePath π F t p.1 p.2) :=
  (measurable_immunePath π hF).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem exposure_hasLaw {Λ : ℝ≥0} (hΛ : 0 < Λ) (i : ℕ) :
    HasLaw (fun ω : ExposureNoise => ω i) (expMeasure Λ) (exposureLaw Λ) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hΛ)
  exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

private theorem exposure_iIndep {Λ : ℝ≥0} (hΛ : 0 < Λ) :
    iIndepFun (fun i (ω : ExposureNoise) => ω i) (exposureLaw Λ) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hΛ)
  exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id

private def GoodWaits (ω : ExposureNoise) : Prop :=
  (∀ i, 0 < ω i) ∧
    Tendsto (fun n => PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) n ω) atTop atTop

private theorem ae_goodWaits {Λ : ℝ≥0} (hΛ : 0 < Λ) : ∀ᵐ ω ∂exposureLaw Λ, GoodWaits ω :=
  (PoissonProcess.ae_interarrival_pos hΛ (exposure_hasLaw hΛ)).and
    (PoissonProcess.ae_arrivalTime_tendsto hΛ (exposure_hasLaw hΛ) (exposure_iIndep hΛ))

private theorem arrivalTime_seqCons (b : ℝ) (ω : ExposureNoise) (k : ℕ) :
    PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) (k + 1) (seqCons b ω) =
      b + PoissonProcess.arrivalTime (fun i (ω : ExposureNoise) => ω i) k ω := by
  simp [PoissonProcess.arrivalTime, Finset.sum_range_succ', PoissonProcess.seqCons, add_comm]

private theorem goodWaits_seqCons {b : ℝ} {ω : ExposureNoise} (hb : 0 < b)
    (hω : GoodWaits ω) : GoodWaits (seqCons b ω) := by
  refine ⟨fun i => ?_, ?_⟩
  · cases i with
    | zero => exact hb
    | succ i => exact hω.1 i
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [arrivalTime_seqCons]
    exact tendsto_atTop_add_const_left _ _ hω.2

private theorem postExposure_seqCons (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (y : ImmuneLevel) (b : ℝ) (ω : ExposureNoise) (k : ℕ) :
    postExposure π F y (seqCons b ω) (k + 1) = postExposure π F (F (π b y)) ω k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change F (π (ω n) (postExposure π F y (seqCons b ω) (n + 1))) =
      F (π (ω n) (postExposure π F (F (π b y)) ω n))
    rw [ih]

private theorem count_seqCons_before (t : ℝ≥0) {b : ℝ} {ω : ExposureNoise}
    (h : (t : ℝ) < b) (hω : GoodWaits ω) :
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t (seqCons b ω) = 0 := by
  have hgood := goodWaits_seqCons (t.coe_nonneg.trans_lt h) hω
  rw [PoissonProcess.count_eq_iff (ω := seqCons b ω) hgood.1 hgood.2]
  exact ⟨t.coe_nonneg, by simpa [PoissonProcess.arrivalTime, PoissonProcess.seqCons] using h⟩

private theorem immunePath_of_zero (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) (ω : ExposureNoise)
    (h : PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = 0) :
    immunePath π F t y ω = π t y := by
  simp [immunePath, h, PoissonProcess.arrivalTime, postExposure]

private theorem count_seqCons_after (t : ℝ≥0) {b : ℝ} {ω : ExposureNoise}
    (hb : 0 < b) (ht : b ≤ t) (hω : GoodWaits ω) :
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t (seqCons b ω) =
      PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) ((t : ℝ) - b).toNNReal ω + 1 := by
  have hp := goodWaits_seqCons hb hω
  let u := ((t : ℝ) - b).toNNReal
  let n := PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) u ω
  have hgap := (PoissonProcess.count_eq_iff (ω := ω) hω.1 hω.2 u n).mp rfl
  have hu : (u : ℝ) = (t : ℝ) - b := Real.coe_toNNReal _ (sub_nonneg.mpr ht)
  rw [hu] at hgap
  change PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t (seqCons b ω) = n + 1
  rw [PoissonProcess.count_eq_iff (ω := seqCons b ω) hp.1 hp.2, arrivalTime_seqCons,
    arrivalTime_seqCons]
  exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩

private theorem immunePath_seqCons_after (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) {b : ℝ} {ω : ExposureNoise}
    (hb : 0 < b) (ht : b ≤ t) (hω : GoodWaits ω) :
    immunePath π F t y (seqCons b ω) = immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω := by
  unfold immunePath
  dsimp only
  rw [count_seqCons_after t hb ht hω, arrivalTime_seqCons, postExposure_seqCons,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
  congr 1
  ring

end PathLaw

section Renewal

open PoissonProcess (seqCons)

variable {Λ : ℝ≥0} {π : Flow ℝ ImmuneLevel} {F : ImmuneLevel → ImmuneLevel}

private theorem exposure_probability (hΛ : 0 < Λ) : IsProbabilityMeasure (exposureLaw Λ) := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hΛ)
  unfold exposureLaw
  infer_instance

private theorem lintegral_exposure_cons (hΛ : 0 < Λ) {H : ExposureNoise → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω, H ω ∂exposureLaw Λ =
      ∫⁻ b, ∫⁻ ω, H (seqCons b ω) ∂exposureLaw Λ ∂expMeasure Λ := by
  have : IsProbabilityMeasure (exposureLaw Λ) := exposure_probability hΛ
  have hmap : ((expMeasure Λ).prod (exposureLaw Λ)).map
      (fun p ↦ seqCons p.1 p.2) = exposureLaw Λ := PoissonProcess.map_seqCons_expSeq hΛ
  conv_lhs => rw [← hmap]
  rw [lintegral_map hH PoissonProcess.measurable_seqCons]
  have h : Measurable (fun p : ℝ × ExposureNoise => H (seqCons p.1 p.2)) :=
    hH.comp PoissonProcess.measurable_seqCons
  exact lintegral_prod _ h.aemeasurable

private theorem ae_expMeasure_pos (hΛ : 0 < Λ) : ∀ᵐ b ∂expMeasure Λ, 0 < (b : ℝ) := by
  have h : HasLaw (id : ℝ → ℝ) (expMeasure Λ) (expMeasure Λ) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact (PoissonProcess.ae_interarrival_pos hΛ (fun _ : ℕ => h)).mono fun _ hb => hb 0

private theorem measurable_path (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel) :
    Measurable (immunePath π F t y) := by
  change Measurable ((fun p : ImmuneLevel × ExposureNoise => immunePath π F t p.1 p.2) ∘ Prod.mk y)
  exact (measurable_immunePath_fixed π hF t).comp measurable_prodMk_left

private theorem measurable_countFixed (t : ℝ≥0) :
    Measurable (PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t) := by
  change Measurable ((fun p : ℝ≥0 × ExposureNoise =>
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) p.1 p.2) ∘ Prod.mk t)
  exact measurable_count.comp measurable_prodMk_left

private theorem measurableSet_generation (t : ℝ≥0) (k : ℕ) :
    MeasurableSet {ω | PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = k} :=
  measurableSet_eq_fun (measurable_countFixed t) measurable_const

private theorem measurableSet_generation_test (hF : Measurable F) {Γ : Set ImmuneLevel}
    (hΓ : MeasurableSet Γ) (k : ℕ) : MeasurableSet
      {p : (ℝ≥0 × ImmuneLevel) × ExposureNoise |
        PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) p.1.1 p.2 = k ∧
          immunePath π F p.1.1 p.1.2 p.2 ∈ Γ} :=
  have h : Measurable (fun p : (ℝ≥0 × ImmuneLevel) × ExposureNoise => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  (measurableSet_eq_fun (measurable_count.comp h) measurable_const).inter
    (measurable_immunePath π hF hΓ)

private theorem generation_apply (hF : Measurable F) (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel)
    {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) :
    generation Λ π F k t y Γ =
      exposureLaw Λ {ω | PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = k ∧
        immunePath π F t y ω ∈ Γ} := by
  rw [generation, Measure.map_apply (measurable_path hF t y) hΓ,
    Measure.restrict_apply (measurable_path hF t y hΓ), inter_comm]
  rfl

private theorem measurable_generation (hΛ : 0 < Λ) (hF : Measurable F)
    {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) (k : ℕ) :
    Measurable (fun p : ℝ≥0 × ImmuneLevel => generation Λ π F k p.1 p.2 Γ) := by
  have := exposure_probability hΛ
  simp_rw [generation_apply hF k _ _ hΓ]
  exact measurable_measure_prodMk_left (ν := exposureLaw Λ)
    (measurableSet_generation_test (π := π) hF hΓ k)

private noncomputable def transition (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (t : ℝ≥0) (y : ImmuneLevel) : Measure ImmuneLevel :=
  (exposureLaw Λ).map (immunePath π F t y)

private theorem transition_apply (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel)
    {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) :
    transition Λ π F t y Γ = exposureLaw Λ {ω | immunePath π F t y ω ∈ Γ} :=
  Measure.map_apply (measurable_path hF t y) hΓ

private theorem measurable_transition (hΛ : 0 < Λ) (hF : Measurable F) :
    Measurable (fun p : ℝ≥0 × ImmuneLevel => transition Λ π F p.1 p.2) := by
  have := exposure_probability hΛ
  apply Measure.measurable_of_measurable_coe
  intro Γ hΓ
  simp_rw [transition_apply hF _ _ hΓ]
  exact measurable_measure_prodMk_left (ν := exposureLaw Λ) (measurable_immunePath π hF hΓ)

private theorem transition_markov (hΛ : 0 < Λ) (hF : Measurable F) (t : ℝ≥0)
    (y : ImmuneLevel) : IsProbabilityMeasure (transition Λ π F t y) := by
  have := exposure_probability hΛ
  exact ⟨by rw [transition_apply hF _ _ MeasurableSet.univ]; simp⟩

private theorem generation_mass (hΛ : 0 < Λ) (hF : Measurable F) (k : ℕ) (t : ℝ≥0)
    (y : ImmuneLevel) :
    generation Λ π F k t y univ =
      ENNReal.ofReal (((Λ : ℝ) * t) ^ k / (k.factorial : ℝ) * Real.exp (-(Λ : ℝ) * t)) := by
  rw [generation_apply hF _ _ _ MeasurableSet.univ]
  simp only [mem_univ, and_true]
  have h := PoissonProcess.hasLaw_count hΛ (exposure_hasLaw hΛ) (exposure_iIndep hΛ) t
  rw [h.measure_eq (p := fun n : ℕ => n = k) (measurableSet_singleton k),
    show {x : ℕ | x = k} = {k} from rfl, poissonMeasure_singleton]
  push_cast
  congr 1
  ring_nf

private theorem generation_zero (hΛ : 0 < Λ) (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel) :
    generation Λ π F 0 t y = noExposure Λ π t y := by
  ext Γ hΓ
  rw [generation_apply hF _ _ _ hΓ, noExposure, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hΓ]
  by_cases hy : π (t : ℝ) y ∈ Γ
  · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
    have hm := generation_mass (π := π) hΛ hF 0 t y
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at hm
    rw [← hm, generation_apply hF _ _ _ MeasurableSet.univ]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_univ, and_true]
    exact ⟨And.left, fun hc => ⟨hc, (immunePath_of_zero π F t y ω hc).symm ▸ hy⟩⟩
  · rw [indicator_of_notMem hy, mul_zero]
    have he : {ω | PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = 0 ∧
        immunePath π F t y ω ∈ Γ} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hc, hω⟩
      exact hy ((immunePath_of_zero π F t y ω hc) ▸ hω)
    rw [he, measure_empty]

private theorem transition_sum (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel) :
    transition Λ π F t y = Measure.sum (fun k => generation Λ π F k t y) := by
  ext Γ hΓ
  rw [transition_apply hF _ _ hΓ, Measure.sum_apply _ hΓ]
  simp_rw [generation_apply hF _ _ _ hΓ]
  let E (k : ℕ) : Set ExposureNoise := {ω |
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = k ∧
      immunePath π F t y ω ∈ Γ}
  have hE : ⋃ k, E k = {ω | immunePath π F t y ω ∈ Γ} := by
    ext ω
    simp only [E, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  change _ = ∑' k, exposureLaw Λ (E k)
  rw [← hE, measure_iUnion]
  · intro i j hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    exact fun _ hi hj => hij (hi.1.symm.trans hj.1)
  · exact fun k => (measurableSet_generation t k).inter (measurable_path hF t y hΓ)

private theorem firstExposure_apply_cumulative (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel)
    {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) :
    firstExposureCumulative Λ π F t y Γ =
      ∫⁻ s in Icc 0 (t : ℝ), ENNReal.ofReal ((Λ : ℝ) * Real.exp (-(Λ : ℝ) * s)) *
        Measure.dirac (F (π s y)) Γ := by
  let B : ℝ → ImmuneLevel := fun s => F (π s y)
  have hB : Measurable B := hF.comp (π.continuous continuous_id continuous_const).measurable
  have hE : MeasurableSet ((B ⁻¹' Γ) ∩ Icc 0 (t : ℝ)) := (hB hΓ).inter measurableSet_Icc
  have hpair : Measurable (fun s : ℝ => (s, B s)) := measurable_id.prodMk hB
  rw [firstExposureCumulative, Measure.map_apply measurable_snd hΓ,
    Measure.restrict_apply (measurable_snd hΓ), firstExposure]
  change (Measure.map (fun s : ℝ => (s, B s)) (expMeasure Λ))
    (Prod.snd ⁻¹' Γ ∩ Icc 0 (t : ℝ) ×ˢ univ) = _
  rw [Measure.map_apply hpair
    ((measurable_snd hΓ).inter (measurableSet_Icc.prod MeasurableSet.univ))]
  rw [show (fun s : ℝ => (s, B s)) ⁻¹' (Prod.snd ⁻¹' Γ ∩ Icc 0 (t : ℝ) ×ˢ univ) =
      (B ⁻¹' Γ) ∩ Icc 0 (t : ℝ) by ext s; simp]
  rw [expMeasure, gammaMeasure, withDensity_apply _ hE]
  rw [← Measure.restrict_restrict (hB hΓ)]
  rw [← lintegral_indicator (hB hΓ)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Measure.dirac_apply' _ hΓ]
  have hd : gammaPDF 1 (Λ : ℝ) s = ENNReal.ofReal ((Λ : ℝ) * Real.exp (-(Λ : ℝ) * s)) :=
    by change exponentialPDF _ _ = _
       simpa only [neg_mul] using (exponentialPDF_of_nonneg (r := (Λ : ℝ)) hs.1)
  change (B ⁻¹' Γ).indicator (gammaPDF 1 Λ) s = _ * Γ.indicator 1 (B s)
  by_cases hs' : B s ∈ Γ <;> simp [hs', hd]

end Renewal

section FirstWait

open PoissonProcess (seqCons)

variable {Λ : ℝ≥0} {π : Flow ℝ ImmuneLevel} {F : ImmuneLevel → ImmuneLevel}

-- The exponential measure gives mass zero to the part where s ≤ 0. In particular the
-- difference between [0,t] and (0,t] does not require a positive-horizon hypothesis.
private theorem lintegral_firstExposure (hF : Measurable F) (t : ℝ≥0) (y : ImmuneLevel)
    {G : ℝ≥0 × ImmuneLevel → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ sz in Icc 0 (t : ℝ) ×ˢ univ, G (((t : ℝ) - sz.1).toNNReal, sz.2)
        ∂firstExposure Λ π F y) =
      ∫⁻ s in Icc 0 (t : ℝ), G (((t : ℝ) - s).toNNReal, F (π s y)) ∂expMeasure Λ := by
  have hB : Measurable (fun s : ℝ => (s, F (π s y))) :=
    measurable_id.prodMk (hF.comp (π.continuous continuous_id continuous_const).measurable)
  have hm : Measurable (fun sz : ℝ × ImmuneLevel => (((t : ℝ) - sz.1).toNNReal, sz.2)) :=
    (measurable_const.sub measurable_fst).real_toNNReal.prodMk measurable_snd
  have h : Measurable (fun sz : ℝ × ImmuneLevel => G (((t : ℝ) - sz.1).toNNReal, sz.2)) :=
    hG.comp hm
  rw [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ), firstExposure,
    lintegral_map (h.indicator (measurableSet_Icc.prod MeasurableSet.univ)) hB,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Icc 0 (t : ℝ) <;> simp [hs]

private theorem lintegral_split_first (hΛ : 0 < Λ) {H : ExposureNoise → ℝ≥0∞}
    (hH : Measurable H) (t : ℝ≥0) :
    ∫⁻ ω, H ω ∂exposureLaw Λ =
      (∫⁻ b in Ioi (t : ℝ), ∫⁻ ω, H (seqCons b ω) ∂exposureLaw Λ ∂expMeasure Λ) +
      ∫⁻ b in Icc 0 (t : ℝ), ∫⁻ ω, H (seqCons b ω) ∂exposureLaw Λ ∂expMeasure Λ := by
  have := exposure_probability hΛ
  rw [lintegral_exposure_cons hΛ hH, ← lintegral_union measurableSet_Icc]
  · rw [show Ioi (t : ℝ) ∪ Icc 0 (t : ℝ) = Ici (0 : ℝ) by
      ext s
      simp only [mem_union, mem_Ioi, mem_Icc, mem_Ici]
      constructor
      · rintro (h | h)
        · linarith [t.coe_nonneg]
        · exact h.1
      · intro hs
        rcases le_or_gt s (t : ℝ) with h | h
        · exact Or.inr ⟨hs, h⟩
        · exact Or.inl h]
    rw [← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr_ae
    filter_upwards [ae_expMeasure_pos hΛ] with s hs
    rw [indicator_of_mem hs.le]
  · rw [Set.disjoint_left]
    exact fun _ ha hb => (not_lt_of_ge hb.2) ha

private theorem transition_renewal (hΛ : 0 < Λ) (hF : Measurable F)
    (t : ℝ≥0) (y : ImmuneLevel) {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) :
    transition Λ π F t y Γ = noExposure Λ π t y Γ +
      renewalConvolution (firstExposure Λ π F) (transition Λ π F) t y Γ := by
  have := exposure_probability hΛ
  let H : ExposureNoise → ℝ≥0∞ := {ω | immunePath π F t y ω ∈ Γ}.indicator 1
  have hHm : MeasurableSet {ω | immunePath π F t y ω ∈ Γ} := measurable_path hF t y hΓ
  have hH : Measurable H := measurable_const.indicator hHm
  rw [transition_apply hF _ _ hΓ, ← lintegral_indicator_one hHm,
    lintegral_split_first hΛ hH t]
  congr 1
  · have htail : expMeasure (Λ : ℝ) (Ioi (t : ℝ)) =
        ENNReal.ofReal (Real.exp (-(Λ : ℝ) * t)) := by
      have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hΛ)
      simpa [lintegral_indicator_one measurableSet_Ioi, lintegral_const] using
        (PoissonProcess.lintegral_memoryless hΛ t (g := fun _ => 1) measurable_const)
    calc
      _ = ∫⁻ b in Ioi (t : ℝ), Measure.dirac (π (t : ℝ) y) Γ ∂expMeasure Λ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        rw [← show (∫⁻ _ : ExposureNoise, Measure.dirac (π (t : ℝ) y) Γ ∂exposureLaw Λ) =
          Measure.dirac (π (t : ℝ) y) Γ by simp]
        apply lintegral_congr_ae
        filter_upwards [ae_goodWaits hΛ] with ω hω
        have hz := immunePath_of_zero π F t y _ (count_seqCons_before t hb hω)
        rw [Measure.dirac_apply' _ hΓ]
        by_cases hy : π (t : ℝ) y ∈ Γ
        · have hp : seqCons b ω ∈ {ω | immunePath π F t y ω ∈ Γ} := by
            change immunePath π F t y (seqCons b ω) ∈ Γ
            rwa [hz]
          dsimp only [H]
          rw [indicator_of_mem hp, indicator_of_mem hy, Pi.one_apply, Pi.one_apply]
        · have hp : seqCons b ω ∉ {ω | immunePath π F t y ω ∈ Γ} := fun h => hy (hz ▸ h)
          dsimp only [H]
          rw [indicator_of_notMem hp, indicator_of_notMem hy]
      _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, htail,
        noExposure, smul_apply, smul_eq_mul, mul_comm]
  · unfold renewalConvolution
    have h : Measurable (fun p : ℝ≥0 × ImmuneLevel => transition Λ π F p.1 p.2 Γ) :=
      (Measure.measurable_coe hΓ).comp (measurable_transition hΛ hF)
    rw [lintegral_firstExposure hF t y h]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, (ae_expMeasure_pos hΛ).filter_mono
      (ae_mono (Measure.restrict_le_self (s := Icc 0 (t : ℝ))))] with b hb hbpos
    rw [transition_apply hF _ _ hΓ]
    have hset : MeasurableSet {ω | immunePath π F ((t : ℝ) - b).toNNReal
        (F (π b y)) ω ∈ Γ} := measurable_path hF _ _ hΓ
    rw [← lintegral_indicator_one hset]
    apply lintegral_congr_ae
    filter_upwards [ae_goodWaits hΛ] with ω hω
    have he := immunePath_seqCons_after π F t y hbpos hb.2 hω
    by_cases hΓ' : immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω ∈ Γ
    · have hp : seqCons b ω ∈ {ω | immunePath π F t y ω ∈ Γ} := by
        change immunePath π F t y (seqCons b ω) ∈ Γ
        rwa [he]
      have hq : ω ∈ {ω | immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω ∈ Γ} := hΓ'
      dsimp only [H]
      rw [indicator_of_mem hp, indicator_of_mem hq, Pi.one_apply, Pi.one_apply]
    · have hp : seqCons b ω ∉ {ω | immunePath π F t y ω ∈ Γ} := fun h => hΓ' (he ▸ h)
      have hq : ω ∉ {ω | immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω ∈ Γ} := hΓ'
      dsimp only [H]
      rw [indicator_of_notMem hp, indicator_of_notMem hq]

private theorem generation_succ (hΛ : 0 < Λ) (hF : Measurable F) (k : ℕ)
    (t : ℝ≥0) (y : ImmuneLevel) {Γ : Set ImmuneLevel} (hΓ : MeasurableSet Γ) :
    generation Λ π F (k + 1) t y Γ = renewalConvolution (firstExposure Λ π F)
      (generation Λ π F k) t y Γ := by
  have := exposure_probability hΛ
  let E : Set ExposureNoise := {ω |
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) t ω = k + 1 ∧
      immunePath π F t y ω ∈ Γ}
  have hE : MeasurableSet E := (measurableSet_generation t _).inter (measurable_path hF t y hΓ)
  rw [generation_apply hF _ _ _ hΓ]
  change exposureLaw Λ E = _
  have h : Measurable (E.indicator (1 : ExposureNoise → ℝ≥0∞)) :=
    measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, lintegral_split_first hΛ h t]
  unfold renewalConvolution
  rw [lintegral_firstExposure hF t y (measurable_generation hΛ hF hΓ k)]
  have h0 : (∫⁻ b in Ioi (t : ℝ), ∫⁻ ω, E.indicator 1 (seqCons b ω) ∂exposureLaw Λ
      ∂expMeasure Λ) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_goodWaits hΛ] with ω hω
    simp [E, count_seqCons_before t hb hω]
  rw [h0, zero_add]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, (ae_expMeasure_pos hΛ).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Icc 0 (t : ℝ))))] with b hb hbpos
  rw [generation_apply hF _ _ _ hΓ]
  have hset : MeasurableSet {ω |
      PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) ((t : ℝ) - b).toNNReal ω = k ∧
        immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω ∈ Γ} :=
    (measurableSet_generation _ _).inter (measurable_path hF _ _ hΓ)
  rw [← lintegral_indicator_one hset]
  apply lintegral_congr_ae
  filter_upwards [ae_goodWaits hΛ] with ω hω
  have hcount := count_seqCons_after t hbpos hb.2 hω
  have hpath := immunePath_seqCons_after π F t y hbpos hb.2 hω
  have he : seqCons b ω ∈ E ↔ ω ∈ {ω |
      PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) ((t : ℝ) - b).toNNReal ω = k ∧
        immunePath π F ((t : ℝ) - b).toNNReal (F (π b y)) ω ∈ Γ} := by
    simp only [E, mem_ofPred_eq, hcount, hpath, Nat.add_right_cancel_iff]
  by_cases hp : seqCons b ω ∈ E
  · rw [indicator_of_mem hp, indicator_of_mem (he.mp hp), Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (he.mpr h))]

end FirstWait

section Restart

open PoissonProcess (seqCons)

variable {Λ : ℝ≥0} {π : Flow ℝ ImmuneLevel} {F : ImmuneLevel → ImmuneLevel}

private theorem sub_firstWait_add (a t : ℝ≥0) {b : ℝ} (hb : b ≤ (a : ℝ)) :
    (((a + t : ℝ≥0) : ℝ) - b).toNNReal = ((a : ℝ) - b).toNNReal + t := by
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb),
    Real.coe_toNNReal _ (by linarith [t.coe_nonneg])]
  ring

private theorem restart_before_first (a t : ℝ≥0) (y : ImmuneLevel) {b : ℝ} {ω : ExposureNoise}
    (hb : (a : ℝ) < b) (hω : GoodWaits ω) :
    immunePath π F (a + t) y (seqCons b ω) =
      immunePath π F t (π (a : ℝ) y) (seqCons (b - a) ω) := by
  have hbpos := a.coe_nonneg.trans_lt hb
  have hres := sub_pos.mpr hb
  by_cases hbt : b ≤ ((a + t : ℝ≥0) : ℝ)
  · have hrt : b - (a : ℝ) ≤ t := by push_cast at hbt; linarith
    rw [immunePath_seqCons_after π F _ _ hbpos hbt hω,
      immunePath_seqCons_after π F _ _ hres hrt hω, ← π.map_add]
    have htime : ((↑(a + t) : ℝ) - b) = (t : ℝ) - (b - a) := by push_cast; ring
    rw [htime, sub_add_cancel]
  · have hbt' := lt_of_not_ge hbt
    have hrt : (t : ℝ) < b - a := by push_cast at hbt'; linarith
    rw [immunePath_of_zero π F _ _ _ (count_seqCons_before _ hbt' hω),
      immunePath_of_zero π F _ _ _ (count_seqCons_before _ hrt hω), ← π.map_add,
      NNReal.coe_add, add_comm]

private noncomputable def atCount (a : ℝ≥0) (k : ℕ) (G : ExposureNoise → ℝ≥0∞) :
    ExposureNoise → ℝ≥0∞ :=
  {ω | PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) a ω = k}.indicator G

private theorem measurable_atCount (a : ℝ≥0) (k : ℕ) {G : ExposureNoise → ℝ≥0∞}
    (hG : Measurable G) : Measurable (atCount a k G) :=
  hG.indicator (measurableSet_generation a k)

private theorem lintegral_atCount_zero (hΛ : 0 < Λ) (a : ℝ≥0) {G : ExposureNoise → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, atCount a 0 G ω ∂exposureLaw Λ =
      ∫⁻ b in Ioi (a : ℝ), ∫⁻ ω, G (seqCons b ω) ∂exposureLaw Λ ∂expMeasure Λ := by
  rw [lintegral_split_first hΛ (measurable_atCount _ _ hG) a]
  have h0 : (∫⁻ b in Icc 0 (a : ℝ), ∫⁻ ω, atCount a 0 G (seqCons b ω) ∂exposureLaw Λ
      ∂expMeasure Λ) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, (ae_expMeasure_pos hΛ).filter_mono
      (ae_mono (Measure.restrict_le_self (s := Icc 0 (a : ℝ))))] with b hb hbpos
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_goodWaits hΛ] with ω hω
    simp [atCount, count_seqCons_after a hbpos hb.2 hω]
  rw [h0, add_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  apply lintegral_congr_ae
  filter_upwards [ae_goodWaits hΛ] with ω hω
  simp [atCount, count_seqCons_before a hb hω]

private theorem lintegral_atCount_succ (hΛ : 0 < Λ)
    (G : ℝ≥0 → ImmuneLevel → ExposureNoise → ℝ≥0∞)
    (hG : ∀ a y, Measurable (G a y))
    (hshift : ∀ (a : ℝ≥0) (y : ImmuneLevel) (b : ℝ) (ω : ExposureNoise),
      0 < b → b ≤ (a : ℝ) → GoodWaits ω →
      G a y (seqCons b ω) = G ((a : ℝ) - b).toNNReal (F (π b y)) ω)
    (a : ℝ≥0) (y : ImmuneLevel) (k : ℕ) :
    ∫⁻ ω, atCount a (k + 1) (G a y) ω ∂exposureLaw Λ =
      ∫⁻ b in Icc 0 (a : ℝ), ∫⁻ ω, atCount ((a : ℝ) - b).toNNReal k
        (G ((a : ℝ) - b).toNNReal (F (π b y))) ω ∂exposureLaw Λ ∂expMeasure Λ := by
  rw [lintegral_split_first hΛ (measurable_atCount _ _ (hG a y)) a]
  have h0 : (∫⁻ b in Ioi (a : ℝ), ∫⁻ ω, atCount a (k + 1) (G a y) (seqCons b ω)
      ∂exposureLaw Λ ∂expMeasure Λ) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_goodWaits hΛ] with ω hω
    simp [atCount, count_seqCons_before a hb hω]
  rw [h0, zero_add]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc, (ae_expMeasure_pos hΛ).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Icc 0 (a : ℝ))))] with b hb hbpos
  apply lintegral_congr_ae
  filter_upwards [ae_goodWaits hΛ] with ω hω
  simp [atCount, indicator_apply, count_seqCons_after a hbpos hb.2 hω,
    hshift a y b ω hbpos hb.2 hω]

private theorem lintegral_atCount_sum (a : ℝ≥0) (G : ExposureNoise → ℝ≥0∞) :
    ∫⁻ ω, G ω ∂exposureLaw Λ = ∑' k, ∫⁻ ω, atCount a k G ω ∂exposureLaw Λ := by
  let E (k : ℕ) : Set ExposureNoise := {ω |
    PoissonProcess.count (fun i (ω : ExposureNoise) => ω i) a ω = k}
  have hE : ⋃ k, E k = univ := by
    ext ω
    simp [E]
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    exact fun _ hi hj => hij (hi.symm.trans hj)
  simp_rw [atCount, lintegral_indicator (measurableSet_generation a _)]
  rw [← lintegral_iUnion (fun k => measurableSet_generation a k) hd, hE,
    Measure.restrict_univ]

private theorem deterministic_age_joint (hΛ : 0 < Λ) (hF : Measurable F)
    (a t : ℝ≥0) (y : ImmuneLevel) {A Γ : Set ImmuneLevel}
    (hA : MeasurableSet A) (hΓ : MeasurableSet Γ) :
    exposureLaw Λ {ω | immunePath π F a y ω ∈ A ∧ immunePath π F (a + t) y ω ∈ Γ} =
      ∫⁻ z in A, transition Λ π F t z Γ ∂transition Λ π F a y := by
  let L (s : ℝ≥0) (x : ImmuneLevel) (ω : ExposureNoise) : ℝ≥0∞ :=
    (A ×ˢ Γ).indicator 1 (immunePath π F s x ω, immunePath π F (s + t) x ω)
  let V (z : ImmuneLevel) : ℝ≥0∞ := A.indicator (fun z => transition Λ π F t z Γ) z
  let R (s : ℝ≥0) (x : ImmuneLevel) (ω : ExposureNoise) := V (immunePath π F s x ω)
  have hV : Measurable V := ((Measure.measurable_coe hΓ).comp
    ((measurable_transition hΛ hF).comp (measurable_const.prodMk measurable_id))).indicator hA
  have hL (s : ℝ≥0) (x : ImmuneLevel) : Measurable (L s x) :=
    (measurable_const.indicator (hA.prod hΓ)).comp
      ((measurable_path hF s x).prodMk (measurable_path hF (s + t) x))
  have hR (s : ℝ≥0) (x : ImmuneLevel) : Measurable (R s x) :=
    hV.comp (measurable_path hF s x)
  have hls (s : ℝ≥0) (x : ImmuneLevel) (b : ℝ) (ω : ExposureNoise)
      (hb : 0 < b) (hbs : b ≤ (s : ℝ)) (hω : GoodWaits ω) :
      L s x (seqCons b ω) = L ((s : ℝ) - b).toNNReal (F (π b x)) ω := by
    have hbt : b ≤ ((s + t : ℝ≥0) : ℝ) := by push_cast; linarith [t.coe_nonneg]
    simp only [L, immunePath_seqCons_after π F s x hb hbs hω,
      immunePath_seqCons_after π F (s + t) x hb hbt hω, sub_firstWait_add s t hbs]
  have hrs (s : ℝ≥0) (x : ImmuneLevel) (b : ℝ) (ω : ExposureNoise)
      (hb : 0 < b) (hbs : b ≤ (s : ℝ)) (hω : GoodWaits ω) :
      R s x (seqCons b ω) = R ((s : ℝ) - b).toNNReal (F (π b x)) ω := by
    simp only [R, immunePath_seqCons_after π F s x hb hbs hω]
  have he (k : ℕ) (s : ℝ≥0) (x : ImmuneLevel) :
      ∫⁻ ω, atCount s k (L s x) ω ∂exposureLaw Λ =
        ∫⁻ ω, atCount s k (R s x) ω ∂exposureLaw Λ := by
    induction k generalizing s x with
    | zero =>
      rw [lintegral_atCount_zero hΛ s (hL s x), lintegral_atCount_zero hΛ s (hR s x)]
      let z := π (s : ℝ) x
      let W : ExposureNoise → ℝ≥0∞ := fun ω =>
        (A ×ˢ Γ).indicator 1 (z, immunePath π F t z ω)
      have hW : Measurable W := (measurable_const.indicator (hA.prod hΓ)).comp
        (measurable_const.prodMk (measurable_path hF t z))
      have := exposure_probability hΛ
      let u : ℝ → ℝ≥0∞ := fun b => ∫⁻ ω, W (seqCons b ω) ∂exposureLaw Λ
      have hu : Measurable u := (hW.comp PoissonProcess.measurable_seqCons).lintegral_prod_right'
      have hl0 : (∫⁻ b in Ioi (s : ℝ), ∫⁻ ω, L s x (seqCons b ω) ∂exposureLaw Λ
          ∂expMeasure Λ) = ∫⁻ b in Ioi (s : ℝ), u (b - s) ∂expMeasure Λ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        apply lintegral_congr_ae
        filter_upwards [ae_goodWaits hΛ] with ω hω
        simp only [L, W, z, immunePath_of_zero π F s x _ (count_seqCons_before s hb hω),
          restart_before_first s t x hb hω]
      have hr0 : (∫⁻ b in Ioi (s : ℝ), ∫⁻ ω, R s x (seqCons b ω) ∂exposureLaw Λ
          ∂expMeasure Λ) = ∫⁻ b in Ioi (s : ℝ), V z ∂expMeasure Λ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
        rw [← show (∫⁻ _ : ExposureNoise, V z ∂exposureLaw Λ) = V z by simp]
        apply lintegral_congr_ae
        filter_upwards [ae_goodWaits hΛ] with ω hω
        simp only [R, z, immunePath_of_zero π F s x _ (count_seqCons_before s hb hω)]
      have hwv : ∫⁻ ω, W ω ∂exposureLaw Λ = V z := by
        by_cases hz : z ∈ A
        · have hW' : W = {ω | immunePath π F t z ω ∈ Γ}.indicator 1 := by
            funext ω
            by_cases hω : immunePath π F t z ω ∈ Γ <;> simp [W, hz, hω]
          have hset : MeasurableSet {ω | immunePath π F t z ω ∈ Γ} :=
            measurable_path hF t z hΓ
          rw [hW', lintegral_indicator_one hset]
          simp [V, hz, transition_apply hF t z hΓ]
        · have hW' : W = 0 := by
            funext ω
            simp [W, hz]
          simp [hW', V, hz]
      rw [hl0, hr0, ← lintegral_indicator measurableSet_Ioi,
        PoissonProcess.lintegral_memoryless hΛ s hu, ← lintegral_exposure_cons hΛ hW, hwv]
      have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hΛ)
      have ht : expMeasure (Λ : ℝ) (Ioi (s : ℝ)) =
          ENNReal.ofReal (Real.exp (-(Λ : ℝ) * s)) := by
        simpa [lintegral_indicator_one measurableSet_Ioi, lintegral_const] using
          (PoissonProcess.lintegral_memoryless hΛ s (g := fun _ => 1) measurable_const)
      rw [lintegral_const, Measure.restrict_apply_univ, ht, mul_comm, neg_mul]
    | succ k ih =>
      rw [lintegral_atCount_succ hΛ L hL hls, lintegral_atCount_succ hΛ R hR hrs]
      simp_rw [ih]
  have hE : MeasurableSet {ω | immunePath π F a y ω ∈ A ∧
      immunePath π F (a + t) y ω ∈ Γ} :=
    (measurable_path hF a y hA).inter (measurable_path hF (a + t) y hΓ)
  rw [← lintegral_indicator_one hE, ← lintegral_indicator hA, transition, lintegral_map hV
    (measurable_path hF a y)]
  change ∫⁻ ω, L a y ω ∂exposureLaw Λ = ∫⁻ ω, R a y ω ∂exposureLaw Λ
  rw [lintegral_atCount_sum a (L a y), lintegral_atCount_sum a (R a y)]
  simp_rw [he]

end Restart

set_option linter.unusedVariables false in
/-- The waning-boosting process has an age-independent transition kernel satisfying the
first-exposure renewal equation and its generation expansion. The generation law counts
exactly `k` exposures and has Poisson mass; the full transition law has mass one.

Waning is specified by an all-real-time flow solving `g < 0`, with limits zero forward and
infinity backward. Its integral time coordinate is bijective and translates under the flow.
Boosting is continuously differentiable on positive levels, exceeds the current level,
decreases below the positive threshold and increases above it, diverges at zero, and has
asymptotic increment `δ` and derivative one. Values of `f` and `g` outside positive levels
are immaterial. Borel measurability of the path and kernel is asserted explicitly.

The product of exponential waits is an exogenous Poisson driver shared by every starting
state, rather than an independence assertion about the trajectory that it drives.
The conditional transition claim is stated as the joint-law identity for measurable sets
at ages `a` and `a+t`, avoiding conditioning on a possibly null singleton. Every elapsed
time is nonnegative, including zero. The first-exposure convolution uses its joint time-state
measure, not its cumulative state marginal as an ordinary kernel composition.

The monotonicity and asymptotic hypotheses on the boost are kept from the model;
its continuity suffices for the renewal and deterministic-age laws.

Source: [O. Diekmann et al., *Waning and boosting: on the dynamics of immune status*
(§2, hypotheses H_Λ, H_f and H_g, (2.1)–(2.3), Definitions 2.1–2.3, (2.12)–(2.19);
§4, Lemma 4.3 and (4.4))][diekmann2018waning].
The joint-law proof at deterministic ages and the change of variables without continuity
of the waning derivative are derived here. -/
theorem waning_boosting_renewal
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (g f : ℝ → ℝ) (y_c : ImmuneLevel) (δ : ℝ)
    (π : Flow ℝ ImmuneLevel)
    (hg_neg : ∀ y, 0 < y → g y < 0)
    (hπ_ode : ∀ (t : ℝ) (y : ImmuneLevel),
      HasDerivAt (fun s => (π s y : ℝ)) (g (π t y)) t)
    (hπ_forward : ∀ y, Tendsto (fun t => (π t y : ℝ)) atTop (𝓝 0))
    (hπ_backward : ∀ y, Tendsto (fun t => (π t y : ℝ)) atBot atTop)
    (hf_smooth : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_boost : ∀ y, 0 < y → y < f y)
    (hf_decreasing : StrictAntiOn f (Ioo 0 (y_c : ℝ)))
    (hf_increasing : StrictMonoOn f (Ioi (y_c : ℝ)))
    (hf_zero : Tendsto f (𝓝[>] (0 : ℝ)) atTop)
    (hf_increment : Tendsto (fun y => f y - y) atTop (𝓝 δ))
    (hf_derivative : Tendsto (deriv f) atTop (𝓝 1)) :
    let F := boost f hf_boost
    Function.Bijective (timeCoordinate g y_c) ∧
    (∀ (t : ℝ) (y : ImmuneLevel),
      π t y = Function.invFun (timeCoordinate g y_c) (t + timeCoordinate g y_c y)) ∧
    IsPoissonProcess (PoissonProcess.count (fun (i : ℕ) (ω : ExposureNoise) => ω i)) Λ
      (exposureLaw Λ) ∧
    (∀ᵐ ω ∂exposureLaw Λ, (∀ i, 0 < ω i) ∧
      Tendsto (fun n => PoissonProcess.arrivalTime (fun i ω => ω i) n ω) atTop atTop) ∧
    (∃ Q : ℝ≥0 → Kernel ImmuneLevel ImmuneLevel,
      (∀ t, IsMarkovKernel (Q t)) ∧
      Measurable (fun ty : ℝ≥0 × ImmuneLevel => Q ty.1 ty.2) ∧
      (∀ t, Measurable (fun yω : ImmuneLevel × ExposureNoise =>
        immunePath π F t yω.1 yω.2)) ∧
      (∀ t y, HasLaw (immunePath π F t y) (Q t y) (exposureLaw Λ)) ∧
      (∀ (a t : ℝ≥0) (y : ImmuneLevel) (A Γ : Set ImmuneLevel),
        MeasurableSet A → MeasurableSet Γ →
        exposureLaw Λ {ω | immunePath π F a y ω ∈ A ∧ immunePath π F (a + t) y ω ∈ Γ} =
          ∫⁻ z in A, Q t z Γ ∂Q a y) ∧
      (∀ t y, generation Λ π F 0 t y = noExposure Λ π t y) ∧
      (∀ (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        firstExposureCumulative Λ π F t y Γ =
          ∫⁻ s in Icc 0 (t : ℝ),
            ENNReal.ofReal ((Λ : ℝ) * Real.exp (-(Λ : ℝ) * s)) *
              Measure.dirac (F (π s y)) Γ) ∧
      (∀ (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        Q t y Γ = noExposure Λ π t y Γ +
          renewalConvolution (firstExposure Λ π F) (fun s z => Q s z) t y Γ) ∧
      (∀ t y, Q t y = Measure.sum (fun k => generation Λ π F k t y)) ∧
      (∀ (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        generation Λ π F (k + 1) t y Γ =
          renewalConvolution (firstExposure Λ π F) (generation Λ π F k) t y Γ) ∧
      (∀ (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel),
        generation Λ π F k t y univ =
          ENNReal.ofReal (((Λ : ℝ) * t) ^ k / (k.factorial : ℝ) *
            Real.exp (-(Λ : ℝ) * t))) ∧
      (∀ t y, Q t y univ = 1)) := by
  dsimp only
  let F := boost f hf_boost
  have hF : Measurable F := (continuous_boost hf_smooth.continuousOn hf_boost).measurable
  obtain ⟨hbij, htime⟩ := timeCoordinate_translation π g y_c hg_neg hπ_ode hπ_forward hπ_backward
  refine ⟨hbij, htime, PoissonProcess.isPoissonProcess_count hΛ
    (exposure_hasLaw hΛ) (exposure_iIndep hΛ), ae_goodWaits hΛ, ?_⟩
  let Q (t : ℝ≥0) : Kernel ImmuneLevel ImmuneLevel :=
    ⟨transition Λ π F t, (measurable_transition hΛ hF).comp
      (measurable_const.prodMk measurable_id)⟩
  refine ⟨Q, ?_, ?_, measurable_immunePath_fixed π hF, ?_, ?_,
    generation_zero hΛ hF, firstExposure_apply_cumulative hF, ?_, ?_,
    generation_succ hΛ hF, generation_mass hΛ hF, ?_⟩
  · exact fun t => ⟨transition_markov hΛ hF t⟩
  · exact measurable_transition hΛ hF
  · exact fun t y => ⟨(measurable_path hF t y).aemeasurable, rfl⟩
  · exact fun a t y A Γ hA hΓ => deterministic_age_joint hΛ hF a t y hA hΓ
  · exact fun t y Γ hΓ => transition_renewal hΛ hF t y hΓ
  · exact transition_sum hF
  · intro t y
    exact (transition_markov hΛ hF t y).measure_univ

end WantedExt.Biology.PiecewiseDeterministicWaningBoostingWanted
