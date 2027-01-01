/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Algebra.AffineRecurrence
import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logistic growth between periodic screening rounds

`Rounds.Input.segment n u` uses time elapsed since round `n`. The value at `u = τ`
is the left limit at the next round, not its post-screening value. `Rounds.Input.limit`
computes the limiting interval average when the interval exceeds the threshold.
The fundamental theorem `intervalIntegral.integral_eq_sub_of_hasDerivAt` gives the
average as a constant plus a difference of successive logarithms. That difference
tends to zero by `MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint`.
-/

@[expose] public noncomputable section

open Filter Set Real MathlibExt.AffineRecurrence MathlibExt.Biology.Dynamics.Logistic
open scoped Topology

namespace Rounds

/-- Positive growth, capacity, initial prevalence and screening interval. Participation
and sensitivity lie in `(0,1]` and their product is strictly below one. -/
structure Input where
  /-- Logistic growth rate. -/
  k : ℝ
  /-- Carrying capacity. -/
  K : ℝ
  /-- Initial prevalence, not required to be below capacity. -/
  f : ℝ
  /-- Time between rounds. -/
  τ : ℝ
  /-- Participation fraction. -/
  p : ℝ
  /-- Test sensitivity. -/
  s : ℝ
  /-- Growth is positive. -/
  hk : 0 < k
  /-- Capacity is a positive fraction. -/
  hK : K ∈ Ioc (0 : ℝ) 1
  /-- The initial prevalence is positive. -/
  hf : 0 < f
  /-- Rounds have positive spacing. -/
  hτ : 0 < τ
  /-- Participation is a positive fraction. -/
  hp : p ∈ Ioc (0 : ℝ) 1
  /-- Sensitivity is a positive fraction. -/
  hs : s ∈ Ioc (0 : ℝ) 1
  /-- Not every case is removed at once. -/
  hps : p * s < 1

namespace Input

variable (d : Input)

/-- Fraction remaining immediately after a round. -/
def q := 1 - d.p * d.s

/-- Slope of the recurrence for the logistic coefficient. -/
def a := exp (-d.k * d.τ) / d.q

/-- Constant term of the recurrence for the logistic coefficient. -/
def b := d.p * d.s / d.q

/-- Critical screening interval `-log(1 - ps) / k`. -/
def star := -log d.q / d.k

/-- The coefficient at the start of each segment, with index zero for the initial state. -/
def coeff : ℕ → ℝ
  | 0 => d.K / d.f - 1
  | n + 1 => d.a * coeff n + d.b

/-- The logistic segment at absolute time `nτ + u`, for `0 ≤ u ≤ τ`. Its endpoints
represent the post-round value at `nτ` and the pre-round value at `(n+1)τ`. -/
def segment (n : ℕ) := logistic d.k d.K (d.K / (1 + d.coeff n))

/-- Mean prevalence over the interval between consecutive rounds in elapsed time. -/
def average (n : ℕ) := (∫ u in (0 : ℝ)..d.τ, d.segment n u) / d.τ

/-- The initial condition, coefficient identity and jump law, together with positivity,
the explicit formula and the logistic derivative of each segment including its endpoints. -/
def dynamics : Prop :=
  d.segment 0 0 = d.f ∧ ∀ n,
    d.coeff n = d.K / d.segment n 0 - 1 ∧
    d.segment (n + 1) 0 = d.q * d.segment n d.τ ∧
    ∀ u ∈ Icc 0 d.τ, 0 < d.segment n u ∧
      d.segment n u = d.K / (1 + d.coeff n * exp (-d.k * u)) ∧
      HasDerivAt (d.segment n) (d.k * d.segment n u * (1 - d.segment n u / d.K)) u

private theorem q_pos : 0 < d.q := sub_pos.mpr d.hps

/-- The recurrence has positive slope. -/
theorem a_pos : 0 < d.a := div_pos (exp_pos _) d.q_pos

/-- The recurrence has positive constant term. -/
theorem b_pos : 0 < d.b := div_pos (mul_pos d.hp.1 d.hs.1) d.q_pos

/-- The coefficients follow the affine recurrence with slope `a` and constant term `b`. -/
theorem recurrence : IsAffineRecurrence d.a d.b d.coeff := fun _ => rfl

private theorem step (n : ℕ) :
    1 + d.coeff (n + 1) = (1 + d.coeff n * exp (-d.k * d.τ)) / d.q := by
  rw [d.recurrence n, a, b]
  have hq := d.q_pos
  field_simp
  unfold q
  ring

private theorem den {A u : ℝ} (h : 0 < 1 + A) (hu : 0 ≤ u) :
    0 < 1 + A * exp (-d.k * u) := by
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.hk.le) hu)
  nlinarith [mul_pos h (exp_pos (-d.k * u))]

/-- Each coefficient is strictly greater than `-1`, even when initial prevalence exceeds
capacity. -/
theorem one_add_coeff_pos (n : ℕ) : 0 < 1 + d.coeff n := by
  induction n with
  | zero => simpa [coeff] using div_pos d.hK.1 d.hf
  | succ n ih => rw [d.step]; exact div_pos (d.den ih d.hτ.le) d.q_pos

private theorem segment_zero (n : ℕ) : d.segment n 0 = d.K / (1 + d.coeff n) :=
  logistic_zero _ d.hK.1.ne'

/-- The explicit elapsed-time formula for each nonnegative time in the logistic extension
of a segment. -/
theorem segment_eq (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    d.segment n u = d.K / (1 + d.coeff n * exp (-d.k * u)) := by
  have hK := d.hK.1
  have h := d.one_add_coeff_pos n
  have hd := d.den h hu
  have hx := logistic_denom_pos hK (div_pos hK h) (Or.inl (mul_nonneg d.hk.le hu))
  rw [segment, logistic, div_eq_div_iff hx.ne' hd.ne', neg_mul, exp_neg]
  have he := exp_pos (d.k * u)
  field_simp
  ring

/-- The segments satisfy the screening model, with derivatives given by
`MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic`. -/
theorem satisfies : d.dynamics := by
  have hK := d.hK.1
  refine ⟨?_, fun n => ⟨?_, ?_, fun u hu => ⟨?_, d.segment_eq n hu.1, ?_⟩⟩⟩
  · rw [segment_zero, coeff, add_sub_cancel, div_div_cancel₀]
    exact hK.ne'
  · rw [segment_zero, div_div_cancel₀ hK.ne']
    ring
  · rw [segment_zero, d.step, d.segment_eq n d.hτ.le, div_div_eq_mul_div, mul_div_assoc',
      mul_comm d.K]
  · rw [d.segment_eq n hu.1]
    exact div_pos hK (d.den (d.one_add_coeff_pos n) hu.1)
  · exact hasDerivAt_logistic hK.ne' (logistic_denom_pos hK (div_pos hK (d.one_add_coeff_pos n))
      (Or.inl (mul_nonneg d.hk.le hu.1))).ne'

/-- The screening interval exceeds the critical value exactly when the slope is below one. -/
theorem threshold : d.star < d.τ ↔ d.a < 1 := by
  rw [star, a, div_lt_iff₀ d.hk, div_lt_iff₀ d.q_pos, one_mul, ← lt_log_iff_exp_lt d.q_pos]
  constructor <;> intro h <;> linarith

private theorem primitive (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t => d.K / d.k * log (exp (d.k * t) + d.coeff n)) (d.segment n u) u := by
  have hk := d.hk
  have he := exp_pos (d.k * u)
  have ha : 0 < exp (d.k * u) + d.coeff n := by
    linarith [d.one_add_coeff_pos n, one_le_exp (mul_nonneg hk.le hu)]
  have hd := d.den (d.one_add_coeff_pos n) hu
  rw [d.segment_eq n hu]
  have H := (((((hasDerivAt_id' u).const_mul d.k).exp).add_const (d.coeff n)).log
    ha.ne').const_mul (d.K / d.k)
  convert H using 1
  rw [neg_mul, exp_neg] at hd ⊢
  field_simp

private theorem average_eq (n : ℕ) : d.average n = d.K / d.k *
    (d.k * d.τ + log d.q + (log (1 + d.coeff (n + 1)) - log (1 + d.coeff n))) / d.τ := by
  have hder := fun u (hu : u ∈ uIcc 0 d.τ) => d.primitive n
    (show 0 ≤ u by rw [uIcc_of_le d.hτ.le] at hu; exact hu.1)
  have hi : ContinuousOn (d.segment n) (uIcc 0 d.τ) := by
    intro u hu
    rw [uIcc_of_le d.hτ.le] at hu
    exact (d.satisfies.2 n |>.2.2 u hu).2.2.continuousAt.continuousWithinAt
  have he : exp (d.k * d.τ) + d.coeff n = exp (d.k * d.τ) * d.q * (1 + d.coeff (n + 1)) := by
    rw [d.step, neg_mul, exp_neg]
    have hq := d.q_pos
    have hp := exp_pos (d.k * d.τ)
    field_simp
  rw [average, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi.intervalIntegrable,
    mul_zero, exp_zero, he, log_mul (mul_pos (exp_pos _) d.q_pos).ne' (d.one_add_coeff_pos _).ne',
    log_mul (exp_pos _).ne' d.q_pos.ne', log_exp]
  ring

/-- **Eradication threshold: positive endemic limit.** For every positive initial
prevalence the logistic segments satisfy the screening dynamics. The interval exceeds
`star` exactly when `a < 1`, and then the inter-round averages converge to the strictly
positive value `K (log(1 - ps)/(kτ) + 1)`.

Source: H. de Vries, A. P. M. Wagelmans, E. Hasker, C. Lumbala, P. Lutumba, S. J. de Vlas,
J. van de Klundert, *Forecasting human African trypanosomiasis prevalences from population
screening data using continuous time models*, PLoS Computational Biology (2016),
Eqs. (4)–(8), section “Screening Requirements for Eradication”, Propositions 1–2
(case of a screening interval above `-log(1 - ps)/κ`, proved in S2 Text),
<https://doi.org/10.1371/journal.pcbi.1005103>, PMCID PMC5033383 (not read; unverified). -/
theorem limit : d.dynamics ∧ (d.star < d.τ ↔ d.a < 1) ∧
    (d.star < d.τ → let v := d.K * (log d.q / (d.k * d.τ) + 1)
                    0 < v ∧ Tendsto d.average atTop (𝓝 v)) := by
  refine ⟨d.satisfies, d.threshold, fun h => ?_⟩
  have hk := d.hk
  have ht := d.hτ
  have ha := d.threshold.mp h
  have hlim := affine_tendsto_fixedPoint d.recurrence (by rwa [abs_of_pos d.a_pos])
  have hp : 0 < 1 + d.b / (1 - d.a) := add_pos one_pos (div_pos d.b_pos (sub_pos.mpr ha))
  have hl := (hlim.const_add 1).log hp.ne'
  have hdiff := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  rw [sub_self] at hdiff
  have hv := ((hdiff.const_add (d.k * d.τ + log d.q)).const_mul (d.K / d.k)).div_const d.τ
  rw [add_zero, show d.K / d.k * (d.k * d.τ + log d.q) / d.τ =
    d.K * (log d.q / (d.k * d.τ) + 1) by field_simp; ring] at hv
  refine ⟨mul_pos d.hK.1 ?_, ?_⟩
  · rw [star, div_lt_iff₀ hk] at h
    rw [← neg_lt_iff_pos_add, lt_div_iff₀ (mul_pos hk ht)]
    linarith
  · exact hv.congr fun n => (d.average_eq n).symm

end Input
end Rounds
