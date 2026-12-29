/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Harmonic remainders for the logarithmic divisor mean

Subtracting the harmonic remainder times `log n` from the first Stieltjes sum gives a
monotone approximation with a quadratic error bound.
-/

open Finset Real Filter

namespace MetaMathlibExt.LogarithmicDivisorMean

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

private lemma logStep {a : ℝ} (ha : 0 < a) :
    0 ≤ log (a + 1) - log a ∧ log (a + 1) - log a ≤ 1 / a := by
  refine ⟨sub_nonneg.mpr (log_le_log ha (by linarith)), ?_⟩
  rw [← log_div (by positivity) ha.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans (by field_simp; linarith)

/-- For `n ≥ 1`, let `r = Hₙ - log n - γ` and `d = log (n + 1) - log n`. Then
`d / 2 ≤ r ≤ 0.58 / n` and `r - d / 2 ≤ 1 / (5 n (n + 1))`. -/
public lemma harmonic_error {n : ℕ} (hn : 1 ≤ n) :
    let r := (harmonic n : ℝ) - log n - γ
    let d := log ((n : ℝ) + 1) - log n
    d / 2 ≤ r ∧ r ≤ 0.58 / n ∧ r - d / 2 ≤ 1 / (5 * n * ((n : ℝ) + 1)) := by
  have ha : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  obtain ⟨he, hu⟩ := harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo hn
  have hb : (harmonic n : ℝ) - log (n + 1 / 2) - γ ≤
      7 / (96 * n * ((n : ℝ) + 1)) := hu.le.trans (by field_simp; nlinarith)
  have h₁ := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1 / 2) / n by positivity)
  rw [log_div (by positivity) hp.ne', show ((n : ℝ) + 1 / 2) / n - 1 = 1 / (2 * n) by
    field_simp; ring] at h₁
  let u := ((n : ℝ) + 1 / 2) ^ 2 / (n * ((n : ℝ) + 1))
  have hul : 1 ≤ u := by unfold u; field_simp; nlinarith
  have hlu : log u = 2 * log (n + 1 / 2) - (log n + log (n + 1)) := by
    unfold u
    rw [log_div (by positivity) (by positivity), log_pow, log_mul hp.ne' (by positivity)]
    norm_num
  have h₂ := log_nonneg hul
  have h₃ : log u ≤ 1 / (4 * n * ((n : ℝ) + 1)) :=
    (log_le_sub_one_of_pos (by linarith)).trans (by unfold u; field_simp; nlinarith)
  dsimp only
  refine ⟨by linarith, ?_, ?_⟩
  · have : 7 / (96 * n * ((n : ℝ) + 1)) + 1 / (2 * (n : ℝ)) ≤ 0.58 / (n : ℝ) := by
      field_simp
      linarith
    linarith
  · have : 7 / (96 * n * ((n : ℝ) + 1)) + 1 / (4 * n * ((n : ℝ) + 1)) / 2 ≤
        1 / (5 * n * ((n : ℝ) + 1)) := by field_simp; norm_num
    linarith

private def approx (n : ℕ) : ℝ :=
  (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2 - log n * ((harmonic n : ℝ) - log n - γ)

private lemma step {n : ℕ} (hn : 1 ≤ n) :
    approx (n + 1) ≤ approx n ∧
    approx n - 1 / (5 * (n : ℝ) ^ 2) ≤ approx (n + 1) - 1 / (5 * ((n : ℝ) + 1) ^ 2) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let d := log ((n : ℝ) + 1) - log n
  let b := (harmonic n : ℝ) - log n - γ - d / 2
  have eq : approx n - approx (n + 1) = d * b := by
    unfold approx b d
    rw [sum_Icc_succ_top (by omega), harmonic_succ]
    push_cast
    ring
  obtain ⟨hd, hdu⟩ := logStep hp
  obtain ⟨hr, -, hru⟩ := harmonic_error hn
  have hb : 0 ≤ b := sub_nonneg.mpr hr
  refine ⟨sub_nonneg.mp (eq.symm ▸ (mul_nonneg hd hb : 0 ≤ d * b)), ?_⟩
  have h : d * b ≤ 1 / (5 * (n : ℝ) ^ 2) - 1 / (5 * ((n : ℝ) + 1) ^ 2) := by
    refine (mul_le_mul hdu hru hb (by positivity)).trans ?_
    field_simp
    nlinarith
  linarith

/-- The sums `∑_{k=1}^n log k / k - (log n)² / 2` converge to a real `g`. For `n ≥ 1`,
subtracting `log n · (Hₙ - log n - γ)` leaves a value between `g` and `g + 1 / (5 n²)`. -/
public theorem exists_log_sum_remainder :
    ∃ g : ℝ, Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2) atTop (nhds g) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2 -
          log n * ((harmonic n : ℝ) - log n - γ) - g ∈ Set.Icc 0 (1 / (5 * (n : ℝ) ^ 2)) := by
  let f (n : ℕ) := approx (n + 1)
  have ha : Antitone f := antitone_nat_of_succ_le fun n => (step (Nat.succ_pos n)).1
  have hlow (n m : ℕ) : f n - 1 / (5 * ((n : ℝ) + 1) ^ 2) ≤ f m := by
    rcases le_total n m with h | h
    · have inc : Monotone (fun k : ℕ => f k - 1 / (5 * ((k : ℝ) + 1) ^ 2)) := by
        apply monotone_nat_of_le_succ
        intro k
        simpa only [f, Nat.cast_add_one] using (step (Nat.succ_pos k)).2
      exact (inc h).trans (sub_le_self _ (by positivity))
    · exact (sub_le_self _ (by positivity)).trans (ha h)
  have hb : BddBelow (Set.range f) := by
    refine ⟨f 0 - 1 / (5 * ((0 : ℝ) + 1) ^ 2), ?_⟩
    rintro _ ⟨m, rfl⟩
    simpa only [Nat.cast_zero] using hlow 0 m
  let g := ⨅ n, f n
  have hf : Tendsto approx atTop (nhds g) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf ha hb)
  refine ⟨g, ?_, ?_⟩
  · have hl : Tendsto (fun n : ℕ => log n / n) atTop (nhds 0) := by
      simpa only [Function.comp_def, rpow_one] using
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hr : Tendsto (fun n : ℕ => log n * ((harmonic n : ℝ) - log n - γ)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n : ℕ => 0.58 * (log n / n)) atTop (nhds 0) by
          simpa using hl.const_mul 0.58) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (log_nonneg hp) (by
          linarith [(harmonic_error hn).1, (logStep (show 0 < (n : ℝ) by linarith)).1])
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact (mul_le_mul_of_nonneg_left (harmonic_error hn).2.1 (log_nonneg hp)).trans
          (le_of_eq (by ring))
    simpa only [approx, sub_add_cancel, add_zero] using hf.add hr
  · rintro (_ | n) hn
    · omega
    refine ⟨sub_nonneg.mpr (ciInf_le hb n), ?_⟩
    change f n - g ≤ 1 / (5 * ((n + 1 : ℕ) : ℝ) ^ 2)
    rw [Nat.cast_add_one]
    exact sub_le_comm.mp (le_ciInf (hlow n))

end

end MetaMathlibExt.LogarithmicDivisorMean
