/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Minorization
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted oscillation of the log transition probabilities

The drift controls pairs far from a sublevel. Inside it, removing a common
measure improves the oscillation bound. Both estimates give the same strict
contraction factor. Apply this to each event and sum the successive differences.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open MeasureTheory Filter Set Real Topology
open scoped NNReal ENNReal

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : State p → ℝ} {K η a b : ℝ} {L : ℝ≥0} {D : p.Driver P}

/-- For the log laws sampled at multiples of `L > 0`, the probabilities of each measurable
event are within `B z * r^n` of a common real limit after `n` steps from `z`, for
`0 < r < 1` and a positive function `B`. -/
structure GeometricLimit (D : p.Driver P) (L : ℝ≥0) (r : ℝ) (B : State p → ℝ) : Prop where
  time : 0 < L
  rate : r ∈ Ioo 0 1
  pos : ∀ z, 0 < B z
  approx : ∀ S, MeasurableSet S → ∃ c : ℝ, ∀ z n,
    |(D.law (n • L) z).real S - c| ≤ B z * r ^ (n : ℕ)

variable [IsProbabilityMeasure P]

/-- The real probability of a measurable event is a measurable function of the
initial log levels at any nonnegative time for a probability driver. -/
theorem Driver.event_measurable (D : p.Driver P) (t : ℝ≥0) {S : Set (State p)}
    (hS : MeasurableSet S) : Measurable (fun x => (D.law t x).real S) := by
  exact ((Measure.measurable_coe hS).comp (D.law_measurable t)).ennreal_toReal

/-- For a probability driver and any measure `μ`, `Measure.bind_apply` and `integral_toReal`
express the real mass of a measurable event under `μ.bind (D.law t)` as the integral of its
transition probabilities against `μ`. If the mass is infinite, both sides are zero by convention. -/
theorem Driver.bind_real (D : p.Driver P) (t : ℝ≥0) (μ : Measure (State p)) {S : Set (State p)}
    (hS : MeasurableSet S) : (μ.bind (D.law t)).real S = ∫ x, (D.law t x).real S ∂μ := by
  rw [measureReal_def, Measure.bind_apply hS (D.law_measurable t).aemeasurable]
  exact (integral_toReal (f := fun x => D.law t x S)
    ((Measure.measurable_coe hS).comp (D.law_measurable t)).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

omit [IsProbabilityMeasure P] in
private lemma weight_integral (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    (z : State p) : Integrable (fun y => exp (a * V y)) (D.law L z) ∧
      (∫ y, exp (a * V y) ∂D.law L z) ≤ exp (a * V z) / 2 + b := by
  have hm := hb.bound L le_rfl (le_add_of_nonneg_right bot_le) z
  have hn : 0 ≤ᵐ[D.law L z] fun y => exp (a * V y) :=
    Eventually.of_forall fun y => (exp_pos _).le
  have hi : Integrable (fun y => exp (a * V y)) (D.law L z) :=
    ⟨(continuous_const.mul h.continuous).rexp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hm
  have ho := hb.offset
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm⟩

private lemma sublevel_common (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    (hp : p.cov.PosDef) : ∃ ν : Measure (State p), IsFiniteMeasure ν ∧ 0 < ν.real univ ∧
      ∀ x, exp (a * V x) ≤ 8 * b + 1 → ν ≤ D.law L x := by
  have ha := hb.pos
  have hk := zero_lt_one.trans_le h.large
  have ho := hb.offset
  have ht : 0 < L := show (0 : ℝ) < L by linarith [hb.time]
  let R := K * (8 * b / a)
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨ν, hν, hl⟩ := D.common_measure hp ht hr
  have hν' := hl 0 (by simpa using hr)
  have hf : IsFiniteMeasure ν := ⟨(hν' univ).trans_lt (measure_lt_top _ _)⟩
  refine ⟨ν, hf, ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hν)
    (measure_ne_top _ _), ?_⟩
  intro x hx
  apply hl
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (h.lower x i i.isLt).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  rw [le_div_iff₀ ha]
  linarith [add_one_le_exp (a * V x)]

private lemma centered {f g : State p → ℝ} (hf : ∀ x y, |f x - f y| ≤ g x + g y) :
    ∃ c : ℝ, ∀ x, |f x - c| ≤ g x := by
  let S := range (fun x => f x - g x)
  have upper (y) : f y + g y ∈ upperBounds S := by
    rintro _ ⟨x, rfl⟩
    linarith [(abs_le.mp (hf x y)).2]
  refine ⟨sSup S, fun x => abs_sub_le_iff.mpr ?_⟩
  have hl : f x - g x ≤ sSup S := le_csSup ⟨_, upper 0⟩ (mem_range_self x)
  have hu := csSup_le (show S.Nonempty from range_nonempty _) (upper x)
  constructor <;> linarith

private lemma residual {μ ν : Measure (State p)} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hν : ν ≤ μ) {f W : State p → ℝ} {δ s c : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hf : Integrable f μ) (hw : Integrable W μ) (hn : ∀ y, 0 ≤ W y)
    (hc : ∀ y, |f y - c| ≤ s * (1 + δ * W y)) :
    |(∫ y, f y ∂μ) - c - ∫ y, f y - c ∂ν| ≤
      s * (1 - ν.real univ + δ * ∫ y, W y ∂μ) := by
  let g := fun y => f y - c
  have hg : Integrable g μ := hf.sub (integrable_const _)
  have hsub : μ - ν ≤ μ := Measure.sub_le
  have h1 : (μ - ν).real univ = 1 - ν.real univ := by
    rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hν, measure_univ,
      ENNReal.toReal_sub_of_le (by simpa using hν univ) ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  have hi := integral_add_measure (hg.mono_measure hsub) (hg.mono_measure hν)
  rw [Measure.sub_add_cancel_of_le hν] at hi
  have hg' : ∫ y, g y ∂μ = (∫ y, f y ∂μ) - c := by
    rw [show g = fun y => f y - c from rfl, integral_sub hf (integrable_const c)]
    simp
  rw [← hg']
  change |(∫ y, g y ∂μ) - ∫ y, g y ∂ν| ≤ _
  rw [hi, add_sub_cancel_right, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm g).trans
  have hw' := hw.mono_measure hsub
  have hu : Integrable (fun y => s * (1 + δ * W y)) (μ - ν) :=
    ((integrable_const (1 : ℝ)).add (hw'.const_mul δ)).const_mul s
  apply (integral_mono (hg.mono_measure hsub).norm hu (fun y => hc y)).trans
  rw [integral_const_mul, integral_add (integrable_const _) (hw'.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul, mul_one, h1]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_mono_measure hsub (Eventually.of_forall hn) hw) hδ) _) hs

private lemma pair_bound (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    {x y : State p} {ν : Measure (State p)} [IsFiniteMeasure ν]
    (hx : ν ≤ D.law L x) (hy : ν ≤ D.law L y) {f : State p → ℝ} {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1)
    (hosc : ∀ x y, |f x - f y| ≤ s * (2 + δ * (exp (a * V x) + exp (a * V y)))) :
    |(∫ z, f z ∂D.law L x) - ∫ z, f z ∂D.law L y| ≤
      s * (2 - 2 * ν.real univ + δ * ((exp (a * V x) + exp (a * V y)) / 2 + 2 * b)) := by
  let W (z) := exp (a * V z)
  have hf' (z) : Integrable f (D.law L z) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  obtain ⟨c, hc⟩ := centered (g := fun z => s * (1 + δ * W z)) (f := f) (by
    intro z t
    unfold W
    linarith [hosc z t])
  have res (z) (hz : ν ≤ D.law L z) := residual hz hδ hs (hf' z)
    (weight_integral h hb z).1 (fun _ => (exp_pos _).le) hc
  have hu (z) : s * δ * (∫ l, exp (a * V l) ∂D.law L z) ≤
      s * δ * (exp (a * V z) / 2 + b) :=
    mul_le_mul_of_nonneg_left (weight_integral h hb z).2 (mul_nonneg hs hδ)
  rw [abs_sub_le_iff]
  have h1 := abs_le.mp (res x hx)
  have h2 := abs_le.mp (res y hy)
  constructor <;> linarith [hu x, hu y]

private lemma strict_contraction (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    (hp : p.cov.PosDef) : ∃ δ r : ℝ, 0 < δ ∧ r ∈ Ioo 0 1 ∧
      ∀ {f : State p → ℝ} {s : ℝ}, 0 ≤ s → Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x y, |f x - f y| ≤ s * (2 + δ * (exp (a * V x) + exp (a * V y)))) →
      ∀ x y, |(∫ z, f z ∂D.law L x) - ∫ z, f z ∂D.law L y| ≤
        s * r * (2 + δ * (exp (a * V x) + exp (a * V y))) := by
  obtain ⟨ν, hν, hm, hmin⟩ := sublevel_common h hb hp
  have hpos := hb.offset
  let δ := ν.real univ / (2 * b)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hd : δ * (2 * b) = ν.real univ := div_mul_cancel₀ _ (by positivity)
  let γ := δ * b / (2 + δ * (8 * b + 1))
  have hγ : 0 < γ := by unfold γ; positivity
  have he : γ * (2 + δ * (8 * b + 1)) = δ * b := div_mul_cancel₀ _ (by positivity)
  have hγ' : γ ≤ 1 / 8 := by
    unfold γ
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨δ, 1 - γ, hδ, ⟨by linarith, by linarith⟩, ?_⟩
  intro f s hs hf hbound hosc x y
  let S := exp (a * V x) + exp (a * V y)
  rw [mul_assoc]
  rcases le_or_gt S (8 * b + 1) with hsmall | hlarge
  · have hx : exp (a * V x) ≤ 8 * b + 1 := (le_add_of_nonneg_right (exp_pos _).le).trans hsmall
    have hy : exp (a * V y) ≤ 8 * b + 1 := (le_add_of_nonneg_left (exp_pos _).le).trans hsmall
    apply (pair_bound h hb (hmin x hx) (hmin y hy) hδ.le hs hf hbound hosc).trans
    apply mul_le_mul_of_nonneg_left _ hs
    change 2 - 2 * ν.real univ + δ * (S / 2 + 2 * b) ≤ (1 - γ) * (2 + δ * S)
    have hs0 : 0 ≤ S := by unfold S; positivity
    linarith [mul_le_mul_of_nonneg_left hsmall (mul_pos hγ hδ).le, mul_nonneg hδ.le hs0]
  apply (pair_bound h hb (x := x) (y := y) (ν := 0) bot_le bot_le hδ.le hs hf hbound hosc).trans
  apply mul_le_mul_of_nonneg_left _ hs
  change 2 - 2 * (0 : Measure (State p)).real univ + δ * (S / 2 + 2 * b) ≤
    (1 - γ) * (2 + δ * S)
  have hs0 : 0 ≤ S := by unfold S; positivity
  have h0 : (0 : Measure (State p)).real univ = 0 := by simp
  linarith [mul_le_mul_of_nonneg_right hγ' (mul_nonneg hδ.le hs0),
    mul_le_mul_of_nonneg_left hlarge.le hδ.le, show 0 ≤ γ * δ * (8 * b + 1) by positivity]

private lemma event_decay (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    (hp : p.cov.PosDef) : ∃ δ r : ℝ, 0 < δ ∧ r ∈ Ioo 0 1 ∧ ∀ S, MeasurableSet S →
      ∀ (n : ℕ) x y, |(D.law (n • L) x).real S - (D.law (n • L) y).real S| ≤
        r ^ n * (2 + δ * (exp (a * V x) + exp (a * V y))) := by
  obtain ⟨δ, r, hδ, hr, hcontr⟩ := strict_contraction h hb hp
  refine ⟨δ, r, hδ, hr, ?_⟩
  intro S hS n
  have h1 (t z) : |(D.law t z).real S| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  induction n with
  | zero =>
    intro x y
    rw [pow_zero, one_mul]
    exact (abs_sub _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans (by
      linarith [show 0 < δ * (exp (a * V x) + exp (a * V y)) by positivity]))
  | succ n ih =>
    intro x y
    rw [succ_nsmul, add_comm, D.law_add, D.law_add, D.bind_real _ _ hS,
      D.bind_real _ _ hS, pow_succ]
    exact hcontr (pow_nonneg hr.1.le n) (D.event_measurable _ hS) (h1 _) ih x y

private lemma event_difference (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Ioo 0 1) {S : Set (State p)} (hS : MeasurableSet S)
    (hdec : ∀ (n : ℕ) x y, |(D.law (n • L) x).real S - (D.law (n • L) y).real S| ≤
        r ^ n * (2 + δ * (exp (a * V x) + exp (a * V y)))) (z : State p) (n : ℕ) :
    dist ((D.law (n • L) z).real S) ((D.law ((n + 1) • L) z).real S) ≤
      (2 + δ * (2 * exp (a * V z) + b)) * r ^ n := by
  let f (x) := (D.law (n • L) x).real S
  let W (x) := exp (a * V x)
  let μ := D.law L z
  have hf : Integrable f μ := Integrable.of_bound (D.event_measurable _ hS).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hw : Integrable W μ := (weight_integral h hb z).1
  have hg : Integrable (fun y => r ^ n * (2 + δ * (W z + W y))) μ :=
    ((integrable_const _).add (((integrable_const _).add hw).const_mul δ)).const_mul _
  rw [succ_nsmul, add_comm, D.law_add, D.bind_real _ _ hS, dist_eq_norm]
  change ‖f z - ∫ y, f y ∂μ‖ ≤ _
  have he : f z - ∫ y, f y ∂μ = ∫ y, f z - f y ∂μ := by
    rw [integral_sub (integrable_const _) hf]
    simp [μ]
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ((integrable_const (f z)).sub hf).norm hg (hdec n z)).trans
  have hw' : Integrable (fun y => W z + W y) μ := (integrable_const _).add hw
  rw [integral_const_mul, integral_add (integrable_const _) (hw'.const_mul δ), integral_const_mul,
    integral_add (integrable_const _) hw, integral_const, integral_const, smul_eq_mul, smul_eq_mul]
  have hu : μ.real univ = 1 := by simp [μ]
  rw [hu, one_mul, one_mul, mul_comm _ (r ^ n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1.le _)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hδ.le
  have hx : (∫ y, W y ∂μ) ≤ W z / 2 + b := (weight_integral h hb z).2
  change W z + _ ≤ 2 * W z + b
  linarith [show 0 < W z from exp_pos _]

/-- For a probability driver with positive definite covariance, a full-chain control
and a `MomentBound` at step `L` give uniform geometric convergence over measurable
events, with a limit independent of the initial log levels. -/
theorem Driver.geometric_limit (h : p.BlockControl p.n V K η) (hb : MomentBound D V a L b)
    (hp : p.cov.PosDef) : ∃ r B, GeometricLimit D L r B := by
  obtain ⟨δ, r, hδ, hr, hdec⟩ := event_decay h hb hp
  let C (z : State p) := 2 + δ * (2 * exp (a * V z) + b)
  have hL : 0 < (L : ℝ) := by linarith [hb.time]
  have hb0 := hb.offset
  have h1 := sub_pos.mpr hr.2
  refine ⟨r, fun z => C z / (1 - r), hL, hr, fun z => by unfold C; positivity, ?_⟩
  intro S hS
  let f (z : State p) (n : ℕ) := (D.law (n • L) z).real S
  have hg (z) (n) : dist (f z n) (f z (n + 1)) ≤ C z * r ^ n :=
    event_difference h hb hδ hr hS (hdec S hS) z n
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (C 0) hr.2 (hg 0))
  refine ⟨c, fun z n => ?_⟩
  have hz : Tendsto (f z) atTop (𝓝 c) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const
      (2 + δ * (exp (a * V z) + exp (a * V 0)))
    rw [zero_mul] at ht
    have hdiff : Tendsto (fun n => f z n - f 0 n) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun n => hdec S hS n z 0) ht
    simpa using hdiff.add hc
  rw [div_mul_eq_mul_div, ← Real.dist_eq]
  exact dist_le_of_le_geometric_of_tendsto r (C z) hr.2 (hg z) hz n

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
