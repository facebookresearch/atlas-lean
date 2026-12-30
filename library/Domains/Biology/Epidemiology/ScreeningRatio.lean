/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Probability.Independence.Basic

/-!
# Reproduction numbers under periodic screening

`Cutoffs.ratio` takes expectations over one infected individual from the common population
law and the phase of that individual's tests. The isolation time and the infectiousness
come from the same draw. In particular, the denominator is a population mean, not a
quantity that must be positive for every individual.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Cutoffs

/-- One infection history on integer days, with no load or infectiousness before infection. -/
structure Daily where
  /-- Infection day. -/
  t₀ : ℤ
  /-- Daily viral load. -/
  V : ℤ → ℝ≥0
  /-- Daily infectiousness. -/
  F : ℤ → ℝ≥0
  /-- Symptom-driven isolation day, or `⊤` if asymptomatic. -/
  symptom : WithTop ℤ
  /-- Both profiles vanish before the infection day. -/
  before : ∀ t < t₀, V t = 0 ∧ F t = 0

/-- The random coordinates of the infection history, with the product measurable space. -/
def Daily.data (z : Daily) := (z.t₀, z.V, z.F, z.symptom)

variable {D : ℕ}

/-- Scheduled test days on which the load strictly exceeds the detection limit. -/
def eligible (z : Daily) (φ : Fin D) (L : ℝ≥0) : Set ℤ :=
  {t | L < z.V t ∧ t ≡ (φ.val : ℤ) [ZMOD D]}

open Classical in
/-- First positive test day, or `⊤` if there is no such day. -/
def first (z : Daily) (φ : Fin D) (L : ℝ≥0) : WithTop ℤ :=
  if (eligible z φ L).Nonempty then ↑(sInf (eligible z φ L)) else ⊤

/-- The first positive day is infinite exactly in the empty case. A finite first day
is characterized by minimality among the scheduled positive tests. -/
theorem first_spec (z : Daily) (φ : Fin D) (L : ℝ≥0) :
    (first z φ L = ⊤ ↔ eligible z φ L = ∅) ∧
    ∀ d : ℤ, first z φ L = d ↔ IsLeast (eligible z φ L) d := by
  have hb : BddBelow (eligible z φ L) := by
    refine ⟨z.t₀, fun t ht => le_of_not_gt fun h => ?_⟩
    have hpos := ht.1
    rw [(z.before t h).1] at hpos
    exact (not_lt_of_ge zero_le) hpos
  by_cases h : (eligible z φ L).Nonempty
  · have hm : IsLeast (eligible z φ L) (sInf (eligible z φ L)) :=
      ⟨Int.csInf_mem h hb, fun _ ht => csInf_le hb ht⟩
    rw [first, ite_eq_left h]
    refine ⟨by simp [h.ne_empty], fun d => ?_⟩
    rw [WithTop.coe_inj]
    exact ⟨fun hd => hd ▸ hm, fun hd => hm.unique hd⟩
  · simp [first, not_nonempty_iff_eq_empty.mp h, IsLeast]

/-- Embed an integer day in real time, preserving the missing-day convention. -/
def time := WithTop.map (fun t : ℤ => (t : ℝ))

/-- Isolation occurs at the earlier of the first positive result and symptom isolation.
Turnaround `T` may be a fraction of a day. -/
def cutoff (z : Daily) (φ : Fin D) (L T : ℝ≥0) : WithTop ℝ :=
  min (time (first z φ L) + ↑(T : ℝ)) (time z.symptom)

/-- Infectiousness emitted strictly before `u`, excluding the day of isolation. -/
def amount (z : Daily) (u : WithTop ℝ) : ℝ≥0∞ :=
  ∑' t : ℤ, if ↑(t : ℝ) < u then (z.F t : ℝ≥0∞) else 0

/-- Total infectiousness without isolation. -/
def total (z : Daily) : ℝ≥0∞ := ∑' t : ℤ, (z.F t : ℝ≥0∞)

private theorem amount_le_total (z : Daily) (u : WithTop ℝ) : amount z u ≤ total z := by
  refine tsum_le_tsum fun t => ?_
  split <;> simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Infectiousness emitted under both screening and symptom isolation. -/
def early (z : Ω → Daily) (φ : Ω → Fin D) (L T : ℝ≥0) (ω : Ω) :=
  amount (z ω) (cutoff (z ω) (φ ω) L T)

/-- Infectiousness emitted under symptom isolation alone. -/
def baseline (z : Ω → Daily) (ω : Ω) := amount (z ω) (time (z ω).symptom)

/-- Expected secondary infections when the conditional mean given the history and phase
is the common factor `c` times the emitted infectiousness `g`. -/
def expected (μ : Measure Ω) (c : ℝ≥0) (g : Ω → ℝ≥0∞) := ∫⁻ ω, (c : ℝ≥0∞) * g ω ∂μ

private theorem measurable_first {z : Ω → Daily} {φ : Ω → Fin D}
    (hz : Measurable fun ω => (z ω).data) (hφ : Measurable φ) (L : ℝ≥0) :
    Measurable fun ω => first (z ω) (φ ω) L := by
  apply measurable_of_Iio
  intro u
  have hset : (fun ω => first (z ω) (φ ω) L) ⁻¹' Iio u =
      ⋃ d : ℤ, ⋃ (_ : (d : WithTop ℤ) < u), {ω | d ∈ eligible (z ω) (φ ω) L} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    obtain ⟨htop, hday⟩ := first_spec (z ω) (φ ω) L
    cases h : first (z ω) (φ ω) L with
    | top => simp [htop.mp h]
    | coe t =>
      have hm := (hday t).mp h
      exact ⟨fun ht => ⟨t, ht, hm.1⟩, fun ⟨d, hd, hd'⟩ =>
        (WithTop.coe_le_coe.mpr (hm.2 hd')).trans_lt hd⟩
  rw [hset]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => ?_
  have hv : Measurable fun ω => (z ω).V d := hz.snd.fst.eval
  exact (measurableSet_lt measurable_const hv).inter
    (hφ (Set.toFinite {i : Fin D | d ≡ (i.val : ℤ) [ZMOD D]}).measurableSet)

private theorem measurable_amount {z : Ω → Daily} {u : Ω → WithTop ℝ}
    (hz : Measurable fun ω => (z ω).data) (hu : Measurable u) :
    Measurable fun ω => amount (z ω) (u ω) := by
  unfold amount
  refine Measurable.tsum fun t => ?_
  have hf : Measurable fun ω => (z ω).F t := hz.snd.snd.fst.eval
  exact Measurable.ite (measurableSet_lt measurable_const hu) hf.coe_nnreal_ennreal measurable_const

/-- **Reproduction under periodic screening.** Take one draw from the common law of
independent infected individuals and a measurable uniform phase independent of the
infection, with period `D > 0`. For a nonnegative detection limit and turnaround time,
a common positive proportionality factor, finite expected total infectiousness and a
positive symptom-only mean, both emitted means are finite and the symptom-only
reproduction number is positive. The screened reproduction number is the symptom-only
one times the ratio of the two means, in extended nonnegative reals and ordinary reals.

The period, uniformity and independence assumptions specify the sampling model. The
identity itself holds for other joint laws too. `MeasureTheory.lintegral_const_mul`
and `ENNReal.div_mul_cancel` apply to the population expectations.

Source: D. B. Larremore et al., *Test sensitivity is secondary to frequency and turnaround
time for COVID-19 screening*, Science Advances 7 (2021), eabd5393, Materials and Methods,
“Testing, isolation, and sample-to-answer turnaround times” and “Calibration to achieve
targeted R0 and estimation of R”, <https://doi.org/10.1126/sciadv.abd5393>, PMCID: PMC7775777
(not read; unverified). -/
theorem ratio (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → Daily) (φ : Ω → Fin D)
    (_hD : 0 < D) (hz : Measurable fun ω => (z ω).data) (hφ : Measurable φ)
    (_uniform : ∀ i, μ {ω | φ ω = i} = (D : ℝ≥0∞)⁻¹)
    (_indep : IndepFun (fun ω => (z ω).data) φ μ) (L T c : ℝ≥0) (hc : 0 < c)
    (ht : (∫⁻ ω, total (z ω) ∂μ) < ⊤) (hb : 0 < ∫⁻ ω, baseline z ω ∂μ) :
    (∀ ω, (first (z ω) (φ ω) L = ⊤ ↔ eligible (z ω) (φ ω) L = ∅) ∧
      ∀ d : ℤ, first (z ω) (φ ω) L = d ↔ IsLeast (eligible (z ω) (φ ω) L) d) ∧
    (∫⁻ ω, early z φ L T ω ∂μ) < ⊤ ∧ (∫⁻ ω, baseline z ω ∂μ) < ⊤ ∧
    0 < (expected μ c (baseline z)).toReal ∧
    expected μ c (early z φ L T) = expected μ c (baseline z) *
      ((∫⁻ ω, early z φ L T ω ∂μ) / (∫⁻ ω, baseline z ω ∂μ)) ∧
    (expected μ c (early z φ L T)).toReal = (expected μ c (baseline z)).toReal *
      ((∫⁻ ω, early z φ L T ω ∂μ).toReal / (∫⁻ ω, baseline z ω ∂μ).toReal) := by
  have hs : Measurable fun ω => (z ω).symptom := hz.snd.snd.snd
  have mb : Measurable (baseline z) :=
    measurable_amount hz ((measurable_of_countable time).comp hs)
  have me : Measurable (early z φ L T) := by
    apply measurable_amount hz
    exact (measurable_of_countable fun p : WithTop ℤ × WithTop ℤ =>
      min (time p.1 + ↑(T : ℝ)) (time p.2)).comp ((measurable_first hz hφ L).prodMk hs)
  have fb : (∫⁻ ω, baseline z ω ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => amount_le_total _ _) ht
  have fe : (∫⁻ ω, early z φ L T ω ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => amount_le_total _ _) ht
  have he : expected μ c (early z φ L T) = expected μ c (baseline z) *
      ((∫⁻ ω, early z φ L T ω ∂μ) / (∫⁻ ω, baseline z ω ∂μ)) := by
    rw [expected, expected, lintegral_const_mul _ me, lintegral_const_mul _ mb, mul_assoc,
      mul_comm (∫⁻ ω, baseline z ω ∂μ), ENNReal.div_mul_cancel hb.ne' fb.ne]
  refine ⟨fun ω => first_spec _ _ _, fe, fb, ?_, he, ?_⟩
  · rw [expected, lintegral_const_mul _ mb, ENNReal.toReal_mul]
    exact mul_pos (ENNReal.toReal_pos (ENNReal.coe_pos.mpr hc).ne' ENNReal.coe_ne_top)
      (ENNReal.toReal_pos hb.ne' fb.ne)
  · rw [he, ENNReal.toReal_mul, ENNReal.toReal_div]

end Cutoffs
