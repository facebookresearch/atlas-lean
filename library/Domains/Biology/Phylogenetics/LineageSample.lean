/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeathAbsorption
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# No sampled descendant in a birth–death process

An observation ends the event of interest even if the lineage stays alive. Until the first
observation the lineage count has birth, death, and killing rates `m b`, `m d`, and `m k` in
state `m`. The forward law drops the cemetery mass. At the present each of the `m` remaining
lineages independently escapes sampling with probability `1 - ρ`.
-/

@[expose] public section

namespace LineageSample

open MathlibExt.Probability.KilledLinearBirthDeath
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- Constant per-lineage rates and the probabilities of present sampling and removal. -/
structure Rates where
  /-- Birth or transmission rate. -/
  b : ℝ
  /-- Death or recovery rate. -/
  d : ℝ
  /-- Sampling rate before the present. -/
  k : ℝ
  /-- Probability of sampling a surviving lineage at the present. -/
  ρ : ℝ
  /-- Probability of removal at a sampling event. -/
  r : ℝ
  /-- Births occur at a positive rate. -/
  birth : 0 < b
  /-- The death rate may be zero. -/
  death : 0 ≤ d
  /-- Sampling before the present may be absent. -/
  sampling : 0 ≤ k
  /-- Present sampling includes both probability endpoints. -/
  now : ρ ∈ Icc (0 : ℝ) 1
  /-- Removal includes both probability endpoints. -/
  removal : r ∈ Icc (0 : ℝ) 1

/-- Square root of the discriminant of the no-sample Riccati field. -/
noncomputable def c₁ (R : Rates) := Real.sqrt ((R.b - R.d - R.k) ^ 2 + 4 * R.b * R.k)

/-- Constant determined by the probability of missing one lineage at the present. -/
noncomputable def c₂ (R : Rates) := -(R.b - R.d - 2 * R.b * R.ρ - R.k) / c₁ R

/-- No-sample formula at age `t ≥ 0` for positive discriminant. -/
noncomputable def closed (R : Rates) (t : ℝ) :=
  let x := Real.exp (-c₁ R * t) * (1 - c₂ R)
  (R.b + R.d + R.k + c₁ R * ((x - (1 + c₂ R)) / (x + (1 + c₂ R)))) / (2 * R.b)

/-- With `p t m` the mass of `m` surviving lineages and no earlier observation, the probability
of no sample also at the present. An extinct population is missed with probability one. -/
noncomputable def noneSeen (R : Rates) (p : ℝ → ℕ → ℝ) (t : ℝ) :=
  ∑' m, p t m * (1 - R.ρ) ^ m

/-- The sampled individual is an ancestor precisely on retention and later sampling. The
retention decision is independent of the continuing lineage's future, whose no-sample
probability at age `t` is `f t`. -/
def ancestor (R : Rates) (f : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (retained later : Set Ω), MeasurableSet retained → MeasurableSet later →
    IndepSet retained later P → P.real retained = 1 - R.r → P.real laterᶜ = f t →
    P.real (retained ∩ later) = (1 - R.r) * (1 - f t)

private lemma discriminant (R : Rates) :
    c₁ R ^ 2 = (R.b + R.d + R.k) ^ 2 - 4 * R.b * R.d := by
  rw [c₁, show (R.b - R.d - R.k) ^ 2 + 4 * R.b * R.k =
    (R.b + R.d + R.k) ^ 2 - 4 * R.b * R.d by ring,
    Real.sq_sqrt (riccatiRadicand_nonneg R.birth.le R.death R.sampling)]

private lemma c₂_bound (R : Rates) (hc : 0 < c₁ R) :
    0 ≤ 1 + c₂ R ∧ (0 < R.k + R.ρ → 0 < 1 + c₂ R) := by
  have hb := R.birth
  have hk := R.sampling
  have hr := R.now.1
  have h : R.b - R.d - R.k ≤ c₁ R :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have he : c₂ R * c₁ R = -(R.b - R.d - 2 * R.b * R.ρ - R.k) :=
    div_mul_cancel₀ _ hc.ne'
  constructor
  · apply nonneg_of_mul_nonneg_left _ hc
    nlinarith only [h, he, mul_nonneg hb.le hr]
  intro hpos
  apply pos_of_mul_pos_left _ hc.le
  rcases hk.eq_or_lt with hzero | hposk
  · have hposρ : 0 < R.ρ := by linarith
    nlinarith only [h, he, mul_pos hb hposρ]
  · have hlt : R.b - R.d - R.k < c₁ R :=
      Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
    nlinarith only [hlt, he, mul_nonneg hb.le hr]

-- This denominator stays positive even when the coefficient of the exponential is negative.
private lemma denominator (R : Rates) (hc : 0 < c₁ R) {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-c₁ R * t) * (1 - c₂ R) + (1 + c₂ R) := by
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
  nlinarith only [Real.exp_pos (-c₁ R * t),
    mul_nonneg (sub_nonneg.mpr h) (c₂_bound R hc).1]

private lemma quotient_field (b d k c u v : ℝ) (hb : 0 < b) (hv : 0 < u + v)
    (h : c ^ 2 = (b + d + k) ^ 2 - 4 * b * d) :
    c * ((-c * u * (u + v) - (u - v) * (-c * u)) / (u + v) ^ 2) / (2 * b) =
      riccati b d k ((b + d + k + c * ((u - v) / (u + v))) / (2 * b)) := by
  unfold riccati
  field_simp
  linear_combination -(u + v) ^ 2 * h

private lemma closed_curve (R : Rates) (hc : 0 < c₁ R) :
    IsIntegralCurveOn (closed R) (fun _ => riccati R.b R.d R.k) (Ici 0) := by
  intro t ht
  let u := fun s => Real.exp (-c₁ R * s) * (1 - c₂ R)
  let v := 1 + c₂ R
  have hu : HasDerivAt u (-c₁ R * u t) t := by
    convert (((hasDerivAt_id' t).const_mul (-c₁ R)).exp.mul_const (1 - c₂ R)) using 1
    dsimp [u]
    ring
  have hd : 0 < u t + v := denominator R hc ht
  have hq := (hu.sub_const v).fun_div (hu.add_const v) hd.ne'
  have hg := ((hq.const_mul (c₁ R)).const_add (R.b + R.d + R.k)).div_const (2 * R.b)
  exact (hg.congr_deriv (quotient_field _ _ _ _ _ _ R.birth hd (discriminant R))).hasDerivWithinAt

private lemma closed_initial (R : Rates) (hc : 0 < c₁ R) : closed R 0 = 1 - R.ρ := by
  have hb := R.birth
  simp only [closed, mul_zero, Real.exp_zero, one_mul]
  rw [show 1 - c₂ R + (1 + c₂ R) = 2 by ring, div_eq_iff (by positivity)]
  have he : c₂ R * c₁ R = -(R.b - R.d - 2 * R.b * R.ρ - R.k) :=
    div_mul_cancel₀ _ hc.ne'
  linear_combination -he

private lemma closed_limit (R : Rates) (hc : 0 < c₁ R) (hs : 0 < R.k + R.ρ) :
    Tendsto (closed R) atTop (𝓝 ((R.b + R.d + R.k - c₁ R) / (2 * R.b))) := by
  have hv := (c₂_bound R hc).2 hs
  have hu : Tendsto (fun t => Real.exp (-c₁ R * t) * (1 - c₂ R)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).mul_const
        (1 - c₂ R)
  have hq := (hu.sub_const (1 + c₂ R)).div (hu.add_const (1 + c₂ R)) (by simpa using hv.ne')
  have h := ((hq.const_mul (c₁ R)).const_add (R.b + R.d + R.k)).div_const (2 * R.b)
  simp only [zero_add, zero_sub, neg_div, div_self hv.ne', mul_neg, mul_one, ← sub_eq_add_neg] at h
  exact h

private lemma critical_curve (R : Rates) (hk : R.k = 0) (hd : R.b = R.d) :
    IsIntegralCurveOn (fun t => 1 - R.ρ / (1 + R.b * R.ρ * t))
      (fun _ => riccati R.b R.d R.k) (Ici 0) := by
  intro t ht
  have hpos : 0 < 1 + R.b * R.ρ * t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg R.birth.le R.now.1) ht)
  have hD := ((hasDerivAt_id' t).const_mul (R.b * R.ρ)).const_add 1
  have h := ((hasDerivAt_const t R.ρ).fun_div hD hpos.ne').const_sub 1
  apply h.hasDerivWithinAt.congr_deriv
  dsimp [riccati]
  rw [hk, ← hd]
  field_simp
  ring

private lemma positive_iff (R : Rates) : 0 < c₁ R ↔ 0 < R.k ∨ R.b ≠ R.d := by
  rw [c₁, Real.sqrt_pos]
  rcases R.sampling.eq_or_lt with hk | hk
  · simp [← hk, sq_pos_iff, sub_ne_zero]
  · have hb := R.birth
    exact iff_of_true (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)) (.inl hk)

/-- Starting from one lineage, a forward law exists for the count before the first sample.
For every such law, the probability of no sampled descendant starts at `1 - ρ`, stays in
`[0, 1]`, and solves the Riccati equation with per-lineage birth, death, and sampling rates
`b`, `d`, and `k`. For `k > 0` or `b ≠ d` it equals `closed` and tends to the smaller root
if `k + ρ > 0`. It is one without sampling and `1 - ρ / (1 + b ρ t)` when `k = 0` and `b = d`.
If retention at sampling is independent of the continuing lineage's future, the probability
of being a sampled ancestor at age `t` is `1 - r` times the probability of a later sample.

Source: Gavryushkina A, Welch D, Stadler T, Drummond AJ, *Bayesian inference of sampled
ancestor trees for epidemiology and fossil calibration* (2014), Methods, *The sampled
ancestor birth-death model* (definition of `p₀` and the sampled-ancestor probability),
<https://doi.org/10.1371/journal.pcbi.1003919>, PMCID PMC4263412 (not read; unverified).

Source: T. Stadler, *Sampling-through-time in birth-death trees*, Journal of Theoretical
Biology 267 (2010) 396–404, <https://doi.org/10.1016/j.jtbi.2010.09.010>
(not read; unverified). -/
theorem noSample (R : Rates) :
  (∃ p, IsForwardSolution R.b R.d R.k 1 p) ∧
  ∀ p, IsForwardSolution R.b R.d R.k 1 p →
    let f := noneSeen R p
    f 0 = 1-R.ρ ∧ (∀ t ≥ 0, f t ∈ Icc (0:ℝ) 1) ∧
    IsIntegralCurveOn f (fun _ => riccati R.b R.d R.k) (Ici 0) ∧
    (0 < c₁ R ↔ 0 < R.k ∨ R.b ≠ R.d) ∧
    (0 < c₁ R → (∀ t ≥ 0, f t = closed R t) ∧
      (0 < R.k + R.ρ → Tendsto f atTop (𝓝 ((R.b+R.d+R.k-c₁ R)/(2*R.b))))) ∧
    (R.k = 0 → R.ρ = 0 → ∀ t ≥ 0, f t = 1) ∧
    (R.k = 0 → R.b = R.d → ∀ t ≥ 0, f t = 1-R.ρ/(1+R.b*R.ρ*t)) ∧
    ancestor R f := by
  refine ⟨exists_isForwardSolution R.birth.le R.death R.sampling 1, ?_⟩
  intro p hp f
  have hx : 1 - R.ρ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr R.now.2, sub_le_self _ R.now.1⟩
  have identify {g : ℝ → ℝ} (hg : IsIntegralCurveOn g (fun _ => riccati R.b R.d R.k) (Ici 0))
      (h0 : g 0 = 1 - R.ρ) : ∀ t ≥ 0, f t = g t := by
    intro t ht
    have h := hp.hasSum_pow R.birth.le R.death R.sampling hg (h0.symm ▸ hx) ht
    rw [h0, pow_one] at h
    exact h.tsum_eq
  obtain ⟨g, hg, h0, hbox⟩ := exists_isIntegralCurveOn_riccati (b := R.b) R.death R.sampling hx
  have he := identify hg h0
  refine ⟨(he 0 le_rfl).trans h0, ?_, ?_, positive_iff R, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [he t ht]
    exact hbox t ht
  · intro t ht
    rw [he t ht]
    exact (hg t ht).congr_of_mem he ht
  · intro hc
    have eq := identify (closed_curve R hc) (closed_initial R hc)
    refine ⟨eq, fun hs => (closed_limit R hc hs).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht using (eq t ht).symm
  · intro hk hρ
    apply identify (g := fun _ => 1) _ (by simp [hρ])
    intro t _
    simpa [riccati_one, hk] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Ici 0)
  · intro hk hd
    exact identify (critical_curve R hk hd) (by simp)
  · intro t _ Ω _ P _ retained later _ hl hi hr hf
    rw [measureReal_def, hi.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, hr, ← hf, probReal_compl_eq_one_sub hl, sub_sub_cancel]

/-- Observation count in a potential continuation, stopped at the first sample before the
present. The cemetery mass contributes one observation. With `m` survivors and no earlier
sample, the count is the number of independent present-day marks among those `m` lineages. -/
noncomputable def continuation (R : Rates) (p : ℝ → ℕ → ℝ) (t : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - ∑' m, p t m) • Measure.dirac 1 +
    Measure.sum (fun m => ENNReal.ofReal (p t m) • binomial m ⟨R.ρ, R.now⟩)

/-- For the one-lineage forward law at any age `t ≥ 0`, draw removal with probability `r`
independently of a potential continuation. The continuation has no observation with probability
`noneSeen R p t`. The probability that the sampled lineage is retained and has a sampled
descendant is `(1 - r) (1 - noneSeen R p t)`. -/
theorem sampledAncestor (R : Rates) (p : ℝ → ℕ → ℝ) (hp : IsForwardSolution R.b R.d R.k 1 p)
    {t : ℝ} (ht : 0 ≤ t) :
    let P := (bernoulliMeasure false true ⟨R.r, R.removal⟩).prod (continuation R p t)
    let retained := ({true} : Set Bool) ×ˢ (Set.univ : Set ℕ)
    let later := (Set.univ : Set Bool) ×ˢ ({0} : Set ℕ)ᶜ
    IsProbabilityMeasure P ∧ IndepSet retained later P ∧
      P.real laterᶜ = noneSeen R p t ∧ P.real (retained ∩ later) =
        (1 - R.r) * (1 - noneSeen R p t) := by
  intro P retained later
  obtain ⟨σ, hσ, hsum⟩ := hp.exists_hasSum_le_one R.birth.le R.death R.sampling ht
  have hn := hp.nonneg t ht
  have htotal : IsProbabilityMeasure (continuation R p t) := by
    constructor
    rw [continuation, add_apply, smul_apply, Measure.sum_apply _ .univ]
    simp only [measure_univ, smul_eq_mul, mul_one, smul_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum.summable, ← ENNReal.ofReal_add
      (sub_nonneg.mpr (hsum.tsum_eq.trans_le hσ)) (tsum_nonneg hn), sub_add_cancel,
      ENNReal.ofReal_one]
  have hmiss : (continuation R p t).real {0} = noneSeen R p t := by
    rw [measureReal_def, continuation, add_apply, smul_apply,
      Measure.sum_apply _ (measurableSet_singleton _)]
    simp only [Measure.dirac_apply, Set.indicator_of_notMem (show (1 : ℕ) ∉ ({0} : Set ℕ) by simp),
      mul_zero, zero_add, smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_toReal_eq (fun m => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
    refine tsum_congr fun m => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn m), ← measureReal_def, binomial_real_zero]
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have hr : MeasurableSet retained := (Set.to_countable _).measurableSet
  have hl : MeasurableSet later := (Set.to_countable _).measurableSet
  have hi : IndepSet retained later P := by
    rw [indepSet_iff_measure_inter_eq_mul hr hl P]
    simp only [P, retained, later, Set.prod_inter_prod, inter_univ, univ_inter, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hret : P.real retained = 1 - R.r := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)
  have hlater : P.real laterᶜ = noneSeen R p t := by
    have he : laterᶜ = (Set.univ : Set Bool) ×ˢ ({0} : Set ℕ) := by ext; simp [later]
    rw [he, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
    exact hmiss
  exact ⟨hP, hi, hlater, ((noSample R).2 p hp).2.2.2.2.2.2.2 t ht P retained later hr hl hi
    hret hlater⟩

end LineageSample
