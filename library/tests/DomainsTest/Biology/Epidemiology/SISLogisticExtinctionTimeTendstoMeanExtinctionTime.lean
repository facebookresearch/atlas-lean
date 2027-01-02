/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoMeanExtinctionTime

/-!
# Tests for the mean extinction time of the subcritical SIS logistic epidemic

The SIS logistic matrix is a rate matrix for nonnegative rates, so the theorem applies to the
fixed rates `λ = 1`, `μ = 2` with the whole population initially infected. For `N ≥ 1` the centring
is `log N - 2 log 2`, and the theorem gives `E T_N - log N → γ - 2 log 2`.

Source: G. Brightwell, T. House and M. Luczak, "Extinction times in the subcritical stochastic
SIS logistic epidemic", J. Math. Biol. (2018), Section 1.2 (arXiv:1312.7449).
-/

namespace DomainsTest.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoMeanExtinctionTime

open MeasureTheory ProbabilityTheory Filter Topology Finset
open WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

/-- The SIS logistic matrix is a rate matrix when `λ, μ ≥ 0`. -/
theorem isRateMatrix_sisRateMatrix (N : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsRateMatrix (sisRateMatrix N lam mu) where
  nonneg_of_ne := by
    intro i j hij
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have h1 : 0 ≤ 1 - (i : ℝ) / N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        simp
      · have : (i : ℝ) / N ≤ 1 := (div_le_one (by exact_mod_cast h)).2 (by exact_mod_cast hi)
        linarith
    unfold sisRateMatrix
    split_ifs with h2 h3 h4
    · exact mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) h1
    · exact mul_nonneg hmu (Nat.cast_nonneg _)
    · exact absurd h4.symm hij
    · exact le_rfl
  sum_row := by
    intro i
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · refine sum_eq_zero fun j _ => ?_
      simp [sisRateMatrix, h0]
    set A := lam * (i : ℝ) * (1 - (i : ℝ) / N) with hA
    set B := mu * (i : ℝ) with hB
    let g : ℕ → ℝ := fun n => (if n = (i : ℕ) + 1 then A else 0) +
      (if n = (i : ℕ) - 1 then B else 0) + (if n = (i : ℕ) then -(A + B) else 0)
    have hrow : ∀ j : Fin (N + 1), sisRateMatrix N lam mu i j = g j := fun j => by
      simp only [sisRateMatrix, g, Fin.ext_iff, hA, hB]
      split_ifs <;> first | (exfalso; omega) | ring
    rw [sum_congr rfl (fun j _ => hrow j), Fin.sum_univ_eq_sum_range g (N + 1)]
    simp only [g, sum_add_distrib, sum_ite_eq', mem_range]
    rw [ite_eq_left (show (i : ℕ) - 1 < N + 1 by omega),
      ite_eq_left (show (i : ℕ) < N + 1 by omega)]
    by_cases htop : (i : ℕ) + 1 < N + 1
    · rw [ite_eq_left htop]
      ring
    · rw [ite_eq_right htop]
      have hiN : (i : ℕ) = N := by omega
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hA0 : A = 0 := by
        rw [hA, hiN, div_self hN]
        ring
      rw [hA0]
      ring

/-- For `λ = 1`, `μ = 2` and the population of size `N ≥ 1` initially infected, the centring
is `log N - 2 log 2`. -/
theorem centring_one_two (N : ℕ) (hN : 1 ≤ N) :
    centring N 1 2 (Fin.last N) = Real.log N - 2 * Real.log 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold centring
  rw [Fin.val_last]
  norm_num [hN0]
  ring

/-- **Fixed subcritical rates.** For `λ = 1`, `μ = 2` and the whole population infected at
time `0`, the mean extinction time satisfies `E T_N - log N → γ - 2 log 2`. -/
example : Tendsto (fun N : ℕ =>
    (∫ ω, (extinctionTime N 1 2 (Fin.last N) ω).toReal
      ∂(ctmcInputMeasure (isRateMatrix_sisRateMatrix N zero_le_one zero_le_two)))
      - Real.log N) atTop (𝓝 (Real.eulerMascheroniConstant - 2 * Real.log 2)) := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := tendsto_mean_extinctionTime (fun _ => (1 : ℝ)) (fun _ => 2) (fun N => Fin.last N)
    (fun N => isRateMatrix_sisRateMatrix N zero_le_one zero_le_two)
    ⟨1, 2, one_pos, Eventually.of_forall fun _ => ⟨le_rfl, one_le_two, one_le_two, le_rfl⟩⟩
    (hs.congr fun N => by norm_num)
    (tendsto_natCast_atTop_atTop.congr fun N => by norm_num)
  refine (h.add_const (-(2 * Real.log 2))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [centring_one_two N hN]
  ring

end DomainsTest.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoMeanExtinctionTime
