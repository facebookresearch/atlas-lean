/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftPhase
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Covariance of the shifted prime-power phases

For `σ > 1`, sum the squared norm of the shifted phases with the nonnegative coefficients
of the logarithmic series of zeta at `σ`. The result is exactly the weighted double sum of
the log norms of zeta at `σ + i (α j - α k)`, including all diagonal terms.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex

variable {m : ℕ} {σ : ℝ}

/-- For `σ > 1` and real `t`, the sum of the absolute terms of the logarithmic series at `σ`
weighted by the real parts of the Dirichlet phases at `t` equals `log ‖ζ(σ + i t)‖`.
This takes real parts in `riemannZeta_eq_exp_LSeries`. -/
theorem hasSum_log_norm (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n => (wave n t).re * ‖LSeries.term logCoeff σ n‖)
      (Real.log ‖riemannZeta (σ + t * I)‖) := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have he : exp (LSeries logCoeff (σ + t * I)) = riemannZeta (σ + t * I) := by
    unfold logCoeff
    simpa only [ofReal_div] using riemannZeta_eq_exp_LSeries hs
  rw [← he, norm_exp, Real.log_exp]
  have h : LSeriesSummable logCoeff (σ + t * I) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_logCoeff_le n) hs
  have ha : HasSum (LSeries.term logCoeff (σ + t * I)) (LSeries logCoeff (σ + t * I)) :=
    h.LSeriesHasSum
  refine (Complex.hasSum_re ha).congr_fun fun n => ?_
  rw [term_shift, log_term_real]
  simp [mul_comm]

/-- The nonnegative contribution of the index `n` to the covariance at real part `σ`. -/
noncomputable def varianceTerm (β α : Fin m → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  ‖shiftSum β α n‖ ^ 2 * ‖LSeries.term logCoeff σ n‖

/-- For every real part `σ > 1`, real weights, and real shifts, the sum over positive indices
with the zero term included is the double sum of weighted log norms at the shift differences. -/
theorem hasSum_variance (hσ : 1 < σ) (β α : Fin m → ℝ) :
    HasSum (varianceTerm β α σ) (∑ j, ∑ k, β j * β k *
      Real.log ‖riemannZeta (σ + ((α j - α k : ℝ) : ℂ) * I)‖) := by
  have h := hasSum_sum (s := Finset.univ) (fun j _ =>
    hasSum_sum (s := Finset.univ) (fun k _ =>
      (hasSum_log_norm hσ (α j - α k)).mul_left (β j * β k)))
  refine h.congr_fun fun n => ?_
  simp only [varianceTerm, norm_shiftSum_sq, Finset.sum_mul, mul_assoc]

/-- On a finite set of indices the variance sum at real part `σ > 1` is at most the
diagonal contribution plus twice the contributions for increasing pairs of shifts, indexed
by `j < k`. No ordering of the shift values or signs of the real weights is assumed. -/
theorem sum_variance_le (hσ : 1 < σ) (β α : Fin m → ℝ) (N : Finset ℕ) :
    ∑ n ∈ N, varianceTerm β α σ n ≤
      (∑ j, β j ^ 2) * Real.log ‖riemannZeta σ‖ +
      ∑ j, ∑ k, if j < k then 2 * β j * β k *
        Real.log ‖riemannZeta (σ + ((α j - α k : ℝ) : ℂ) * I)‖ else 0 := by
  let F := fun j k => β j * β k * Real.log ‖riemannZeta (σ + ((α j - α k : ℝ) : ℂ) * I)‖
  have hsym (j k) : F k j = F j k := by
    unfold F
    rw [mul_comm (β k)]
    simpa [← neg_mul, mul_neg] using congrArg (fun z : ℂ => β j * β k * Real.log ‖z‖)
      (riemannZeta_conj ((σ : ℂ) + ((α j - α k : ℝ) : ℂ) * I))
  have hpair (j k) : F j k =
      (if j = k then β j ^ 2 * Real.log ‖riemannZeta σ‖ else 0) +
      (if j < k then F j k else 0) + (if k < j then F k j else 0) := by
    rcases lt_trichotomy j k with h|rfl|h
    · simp [h, h.ne, h.not_gt]
    · simp [F, sq]
    · simp [h, h.ne', h.not_gt, hsym j k]
  have he : (∑ j, ∑ k, F j k) =
      (∑ j, β j ^ 2) * Real.log ‖riemannZeta σ‖ +
        (∑ j, ∑ k, if j < k then F j k else 0) + (∑ j, ∑ k, if k < j then F k j else 0) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (∑ k, F j k) = _ from Finset.sum_congr rfl (fun k _ => hpair j k)]
    simp [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if k < j then F k j else 0)] at he
  have h := hasSum_variance hσ β α
  refine ((h.summable.sum_le_tsum N (fun n _ => by unfold varianceTerm; positivity)).trans_eq
    h.tsum_eq).trans_eq (he.trans ?_)
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j < k <;> simp [h, F]
  ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
