/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.UniversalMultipliers
import Mathlib.Analysis.PSeries

open Set Finset Filter Complex MathlibExt.SeriesMultipliers
open scoped Topology OnePoint

-- Two complex evaluation weights of different phases contribute their lengths, not the length
-- of their sum. The function at infinity does not enter this finite row.
example : let w := fun k : ℕ ↦ if k = 0 then (3 : ℂ) else I
    ‖∑ k ∈ range 2, w k • (ContinuousMap.evalCLM ℂ (k : OnePoint ℕ) : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ)‖
      = 4 := by
  dsimp only; rw [norm_eval_row]; norm_num [sum_range_succ]

private noncomputable def a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
private lemma a_null : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
private lemma a_nn (k : ℕ) : 0 ≤ a k := by unfold a; positivity
private lemma a_anti : Antitone a := by
  intro n m h; apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show n+1 ≤ m+1 by omega)

private lemma a_bv : Summable (fun k ↦ ‖(a k : ℂ) - (a (k+1) : ℂ)‖) := by
  have eq (k : ℕ) : ‖(a k : ℂ) - (a (k+1) : ℂ)‖ = a k - a (k+1) := by
    rw [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr (a_anti (Nat.le_succ _)))]
  simp_rw [eq]
  apply summable_of_sum_range_le (fun k ↦ sub_nonneg.mpr (a_anti (Nat.le_succ k))) (c := a 0)
  intro n; rw [sum_range_sub']; linarith [a_nn n]

-- Reciprocal weights turn arbitrary bounded partial sums into a convergent weighted series.
example (u : ℕ → ℂ) (hu : ∃ M : ℝ, ∀ n, ‖∑ k ∈ range (n+1), u k‖ ≤ M) :
    ∃ b, Tendsto (fun n ↦ ∑ k ∈ range n, (a k : ℂ) * u k) atTop (𝓝 b) := by
  exact (bounded_to_convergent_iff _).mpr ⟨a_bv, by simpa using a_null.ofReal⟩ u hu

-- Adding one keeps finite variation and preserves ordinarily convergent series, but it no
-- longer forces convergence when the input partial sums are only bounded.
example : let v := fun k : ℕ ↦ (1 : ℂ) + a k
    (∀ u : ℕ → ℂ, (∃ A, Tendsto (fun n ↦ ∑ k ∈ range n, u k) atTop (𝓝 A)) →
      ∃ B, Tendsto (fun n ↦ ∑ k ∈ range n, v k * u k) atTop (𝓝 B)) ∧
    ¬ (∀ u : ℕ → ℂ, (∃ M : ℝ, ∀ n, ‖∑ k ∈ range (n+1), u k‖ ≤ M) →
      ∃ B, Tendsto (fun n ↦ ∑ k ∈ range n, v k * u k) atTop (𝓝 B)) := by
  dsimp only; refine ⟨(preserves_convergence_iff _).mpr ?_, ?_⟩
  · simpa only [add_sub_add_left_eq_sub] using a_bv
  · intro H; have z := ((bounded_to_convergent_iff _).mp H).2
    have one := (a_null.ofReal).const_add (1 : ℂ)
    simp only [Complex.ofReal_zero, add_zero] at one
    exact one_ne_zero (tendsto_nhds_unique one z)

-- The alternating signs have infinite variation: at least one ordinarily convergent input
-- is taken to a divergent series, despite the uniform bound one on the weights themselves.
example : ∃ u : ℕ → ℂ, (∃ A, Tendsto (fun n ↦ ∑ k ∈ range n, u k) atTop (𝓝 A)) ∧
    ¬ ∃ B, Tendsto (fun n ↦ ∑ k ∈ range n, (-1 : ℂ)^k * u k) atTop (𝓝 B) := by
  classical
  by_contra! H
  have V := (preserves_convergence_iff (fun k ↦ (-1 : ℂ)^k)).mp H
  have eq (k : ℕ) : ‖(-1 : ℂ)^k - (-1 : ℂ)^(k+1)‖ = 2 := by
    rw [pow_succ, show (-1 : ℂ)^k - (-1)^k * (-1) = 2 * (-1)^k by ring]
    simp
  have z := V.tendsto_atTop_zero; simp only [eq] at z
  have impossible : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds z
  norm_num at impossible

-- Nullity by itself is insufficient. Alternating reciprocal weights tend to zero, but their
-- variation dominates the harmonic series.
example : let v := fun k : ℕ ↦ (-1 : ℂ)^k * (a k : ℂ)
    Tendsto v atTop (𝓝 0) ∧ ¬ (∀ u : ℕ → ℂ,
      (∃ M : ℝ, ∀ n : ℕ, ‖∑ k ∈ range (n+1), u k‖ ≤ M) →
        ∃ B, Tendsto (fun n ↦ ∑ k ∈ range n, v k * u k) atTop (𝓝 B)) := by
  let v := fun k : ℕ ↦ (-1 : ℂ)^k * (a k : ℂ)
  have normv (k : ℕ) : ‖v k‖ = a k := by
    simp only [v, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_of_nonneg (a_nn k)]
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (a_null.congr fun n ↦ (normv n).symm), ?_⟩
  intro H; have hvar := ((bounded_to_convergent_iff v).mp H).1
  have hsum : Summable a := hvar.of_nonneg_of_le a_nn fun k ↦ by
    have diff : v k - v (k+1) = (-1 : ℂ)^k * ((a k + a (k+1) : ℝ) : ℂ) := by
      simp only [v, pow_succ, Complex.ofReal_add]; ring
    rw [diff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_of_nonneg (add_nonneg (a_nn k) (a_nn _))]
    exact le_add_of_nonneg_right (a_nn _)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun k : ℕ ↦ 1/(k:ℝ)) 1).mp
  exact hsum.congr fun k ↦ by simp [a]

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.5, p. 143, refers to
-- Proposition 11.1.5 on p. 142: absolute convergence implies convergence for complex series.
-- The first limit is Mathlib's result. The second checks the additional multiplier conclusion.
example (u v : ℕ → ℂ) (hu : Summable (fun k ↦ ‖u k‖))
    (hv : Summable (fun k ↦ ‖v k - v (k+1)‖)) :
    Tendsto (fun n ↦ ∑ k ∈ range n, u k) atTop (𝓝 (∑' k, u k)) ∧
    ∃ B, Tendsto (fun n ↦ ∑ k ∈ range n, v k * u k) atTop (𝓝 B) := by
  have h := hu.of_norm.tendsto_sum_tsum_nat
  exact ⟨h, (preserves_convergence_iff v).mpr hv u ⟨_, h⟩⟩
