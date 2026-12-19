/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.ExponentialMaximum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # The no-exceedance probability at a moving cutoff -/

public section

open Filter MeasureTheory Real
open scoped Topology NNReal

namespace ProbabilityTheory

private lemma powers_iff_scaled_tail {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (τ : ℝ) :
    Tendsto (fun n ↦ u n ^ n) atTop (𝓝 (exp (-τ))) ↔
      Tendsto (fun n : ℕ ↦ n * (1 - u n)) atTop (𝓝 τ) := by
  constructor
  · intro h
    have hlog : Tendsto (fun n : ℕ ↦ n * log (u n)) atTop (𝓝 (-τ)) := by
      simpa only [log_pow, log_exp] using h.log (exp_pos _).ne'
    have hz : Tendsto (fun n ↦ log (u n)) atTop (𝓝 0) := by
      refine (hlog.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')
    have hpos : ∀ᶠ n in atTop, 0 < u n := by
      filter_upwards [h.eventually_const_lt (exp_pos _), eventually_gt_atTop 0] with n hp hn
      exact lt_of_le_of_ne (hu n) (by rintro he; simp [← he, hn.ne'] at hp)
    -- The extended slope at zero handles even those samples for which u n is exactly one.
    have hs : Tendsto (fun n ↦ dslope exp 0 (log (u n))) atTop (𝓝 1) := by
      have hc := (continuousAt_dslope_same.mpr (differentiableAt_exp (x := 0))).tendsto.comp hz
      simpa only [Function.comp_def, dslope_same, Real.deriv_exp, exp_zero] using hc
    have hprod := hlog.neg.mul hs
    rw [neg_neg, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hpos] with n hn
    have hid := sub_smul_dslope exp 0 (log (u n))
    simp only [sub_zero, smul_eq_mul, exp_log hn, exp_zero] at hid
    change -((n : ℝ) * log (u n)) * _ = _
    rw [neg_mul, mul_assoc, hid]; ring
  · intro h
    have hn : Tendsto (fun n : ℕ ↦ n * (u n - 1)) atTop (𝓝 (-τ)) := by
      exact h.neg.congr fun n ↦ by ring
    simpa only [add_sub_cancel] using tendsto_one_add_pow_exp_of_tendsto hn

/-- **A moving cutoff for the maximum of independent observations with a common law.** Let
$X_1,X_2,\ldots$ be mutually independent real random variables with common distribution
function $F$, and let $M_n$ be the maximum of the first $n$ observations. For any real cutoffs
$t_n$ and any finite $\tau\ge0$, the probability of $M_n\le t_n$ tends to $e^{-\tau}$ if and
only if $n(1-F(t_n))$ tends to $\tau$.

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes*,
University of Copenhagen, Institute of Mathematical Statistics, Preprint 1987 No. 5,
[§1.2, Lemma 1.2.2, equations (1.2.2)–(1.2.3), p. 5](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf#page=8),
restricted to finite $\tau$. -/
theorem tendsto_measureReal_maximum_iff_tendsto_scaled_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) (t : ℕ → ℝ) (τ : ℝ≥0) :
    Tendsto (fun n : ℕ+ ↦ μ.real {ω | (⨆ i : Fin (n : ℕ), X i ω) ≤ t n}) atTop
        (𝓝 (exp (-(τ : ℝ)))) ↔
      Tendsto (fun n : ℕ+ ↦ (n : ℕ) * (1 - cdf ν (t n))) atTop (𝓝 (τ : ℝ)) := by
  have hmax (n : ℕ+) : μ.real {ω | (⨆ i : Fin (n : ℕ), X i ω) ≤ t n} =
      cdf ν (t n) ^ (n : ℕ) := by
    rw [(hind.precomp (Fin.val_injective (n := (n : ℕ)))).measureReal_iSup_le]
    have hsingle (i : Fin (n : ℕ)) : μ.real {ω | X i ω ≤ t n} = cdf ν (t n) :=
      ((hX i).measureReal_eq (p := fun y ↦ y ≤ t n) measurableSet_Iic).trans (cdf_eq_real _ _).symm
    simp_rw [hsingle]; simp
  simp_rw [hmax]
  rw [PNat.tendsto_comp_val_iff (f := fun n ↦ cdf ν (t n) ^ n),
    PNat.tendsto_comp_val_iff (f := fun n : ℕ ↦ n * (1 - cdf ν (t n)))]
  exact powers_iff_scaled_tail (fun n ↦ cdf_nonneg ν (t n)) _

end ProbabilityTheory
