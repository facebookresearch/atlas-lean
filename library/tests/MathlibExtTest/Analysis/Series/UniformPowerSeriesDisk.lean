/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.UniformPowerSeriesDisk
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

open Set Filter Finset Metric MathlibExt.PowerSeries
open scoped Topology

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.2, p. 151:
-- the uniform Cauchy criterion, including the converse for a complete metric target.
example {X Y : Type*} [MetricSpace Y] [CompleteSpace Y] (f : ℕ → X → Y) :
    (∃ g, TendstoUniformly f g atTop) ↔ UniformCauchySeqOn f atTop univ := by
  constructor
  · rintro ⟨g, hg⟩; exact hg.tendstoUniformlyOn.uniformCauchySeqOn
  · intro hc
    choose g hg using fun x : X ↦ cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
    exact ⟨g, tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto (fun x _ ↦ hg x))⟩

private lemma minus_one_gap : ‖(1 : ℂ) - (-1)‖ = 2 := by
  rw [show (1 : ℂ) - (-1) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
  norm_num

-- At -1 the estimate gives the alternating-series tail bound with constant one.
example {a : ℕ → ℝ} (ha : Antitone a) (hn : ∀ k, 0 ≤ a k) {m n : ℕ} (hmn : m ≤ n) :
    ‖(∑ k ∈ range n, (a k : ℂ) * (-1) ^ k) - (∑ k ∈ range m, (a k : ℂ) * (-1) ^ k)‖ ≤ a m := by
  have H := norm_one_sub_mul_tail_le ha hn (z := (-1 : ℂ)) (by simp) hmn
  rw [minus_one_gap] at H; linarith

-- A single term of unit size at -1 attains the factor two in the general estimate.
example : ‖(1 : ℂ) - (-1)‖ * ‖∑ k ∈ range 1, (1 : ℂ) * (-1) ^ k‖ = 2 := by
  rw [minus_one_gap]; simp

private lemma harmonic_criterion {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ 1) :
    (∃ F : ℂ → ℂ, TendstoUniformlyOn
      (fun n z ↦ ∑ k ∈ range n, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z ^ k) F atTop S) ↔
      (1 : ℂ) ∉ closure S := by
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha : Antitone a := fun i j hij ↦ one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have h0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : ¬Summable a := by
    intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ)) 1).mp
    simpa [a] using h
  simpa only [or_iff_right hn] using
    exists_uniform_limit_iff_summable_or_one_notMem_closure ha h0 hS

-- Even though 1 is not in the open disk, approaching it prevents uniform convergence.
example : ¬∃ F : ℂ → ℂ, TendstoUniformlyOn
    (fun n z ↦ ∑ k ∈ range n, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z ^ k) F atTop (ball 0 1) := by
  intro h
  have hS : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz ↦ by simpa using (mem_ball.mp hz).le
  apply (harmonic_criterion hS).mp h
  rw [closure_ball _ one_ne_zero]; simp [mem_closedBall]

-- On the negative half of the disk the same harmonically weighted partial sums converge uniformly.
example : ∃ F : ℂ → ℂ, TendstoUniformlyOn
    (fun n z ↦ ∑ k ∈ range n, ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z ^ k) F atTop
    {z | ‖z‖ ≤ 1 ∧ z.re ≤ 0} := by
  apply (harmonic_criterion (S := {z : ℂ | ‖z‖ ≤ 1 ∧ z.re ≤ 0}) (fun _ hz ↦ hz.1)).mpr
  have hc : IsClosed {z : ℂ | ‖z‖ ≤ 1 ∧ z.re ≤ 0} :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)
  rw [hc.closure_eq]; norm_num

-- Summable geometric coefficients allow the entire closed disk, including 1.
example : ∃ F : ℂ → ℂ, TendstoUniformlyOn
    (fun n z ↦ ∑ k ∈ range n, (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * z ^ k) F atTop (closedBall 0 1) := by
  have ha : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := antitone_nat_of_succ_le fun k ↦ by
    rw [pow_succ]; linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) k]
  apply (exists_uniform_limit_iff_summable_or_one_notMem_closure ha
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun z (hz : z ∈ closedBall (0 : ℂ) 1) ↦ by simpa using mem_closedBall.mp hz)).mpr
  exact Or.inl (summable_geometric_of_lt_one (by norm_num) (by norm_num))
