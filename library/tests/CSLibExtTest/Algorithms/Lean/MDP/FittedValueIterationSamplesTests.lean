/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.FittedValueIterationSamples
import Mathlib.Tactic

/-!
# Tests for fitted value iteration with samples

* With `γ = 1/2` and `K = 2`, the constants of the bound are `3` and `1/2`.
* Sample sizes: if `N ≥ B₁² log (4 |F|² / δ) / (2 ε₁²)` and
  `m ≥ B₂² log (4 N |A| |F| / δ) / (2 ε₂²)`, the probability bound of the theorem is at most `δ`.
-/

open MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.FittedValueIterationSamples

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

-- With `γ = 1/2`, the policy greedy for the second iterate loses at most
-- `3 C (D + 2 ε₁ + ε₂) + ‖V* - V₀‖ / 2`.
example {M : MDP S A ℝ} (hM : M.Stochastic) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : S → ℝ} {C : ℝ}
    (hC : ∀ s a y, M.prob s a y ≤ C * μ y) (F : Finset (S → ℝ)) {B₁ B₂ D : ℝ}
    (hB₁ : ∀ f ∈ F, ∀ g ∈ F, ∀ s, |f s - bellman M (1 / 2) g s| ≤ B₁)
    (hB₂ : ∀ g ∈ F, ∀ s s', g s - g s' ≤ B₂)
    (hD : ∀ g ∈ F, ∃ f ∈ F, ∑ s, μ s * |f s - bellman M (1 / 2) g s| ≤ D)
    {N m : ℕ} (X : Fin N → Ω → S) (Y : Fin N → A → Fin m → Ω → S)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i a j, Measurable (Y i a j)) (hind : iIndepFun X P)
    (hlaw : ∀ i a s (y : Fin m → S), P.real {ω | X i ω = s ∧ ∀ j, Y i a j ω = y j} =
      μ s * ∏ j, M.prob s a (y j))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ 2 * F.card ^ 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) +
        2 * N * Fintype.card A * F.card * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) ∧
      ∀ ω ∈ G, ∀ (V : ℕ → S → ℝ) (π : ℕ → S → A), V 0 ∈ F →
        (∀ k, V (k + 1) ∈ F ∧ ∀ f ∈ F, empiricalLoss M (1 / 2) X Y (V (k + 1)) (V k) ω ≤
          empiricalLoss M (1 / 2) X Y f (V k) ω) →
        (∀ k, policyBellman M (1 / 2) (π k) (V k) = bellman M (1 / 2) (V k)) →
        ∀ s, optimalValue M (1 / 2) hM (by norm_num) (by norm_num) s -
            policyValue M (1 / 2) hM (by norm_num) (by norm_num) (π 2) s ≤
          3 * (C * (D + 2 * ε₁ + ε₂)) +
            1 / 2 * dist (optimalValue M (1 / 2) hM (by norm_num) (by norm_num)) (V 0) := by
  obtain ⟨G, hG, hP, hbound⟩ := optimalValue_sub_policyValue_le_fittedValueIteration hM
    (by norm_num) (by norm_num) hC F hB₁ hB₂ hD X Y hX hY hind hlaw hε₁ hε₂
  refine ⟨G, hG, hP, fun ω hω V π h0 hstep hπ s => ?_⟩
  have h := hbound ω hω V π h0 hstep hπ 2 s
  norm_num at h ⊢
  linarith

-- Sample sizes for which the probability bound of the theorem is at most `δ`.
example {f a N m : ℕ} {B₁ B₂ ε₁ ε₂ δ : ℝ} (hf : 0 < f) (ha : 0 < a) (hN0 : 0 < N)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hN : B₁ ^ 2 * Real.log (4 * f ^ 2 / δ) / (2 * ε₁ ^ 2) ≤ N)
    (hm : B₂ ^ 2 * Real.log (4 * N * a * f / δ) / (2 * ε₂ ^ 2) ≤ m) :
    2 * f ^ 2 * Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) +
      2 * N * a * f * Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) ≤ δ := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  -- `exp (-x) ≤ c` as soon as `log (1 / c) ≤ x`
  have key : ∀ {c x : ℝ}, 0 < c → Real.log (1 / c) ≤ x → Real.exp (-x) ≤ c := by
    intro c x hc hx
    calc Real.exp (-x) ≤ Real.exp (-Real.log (1 / c)) := Real.exp_le_exp.2 (by linarith)
      _ = c := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hc]
  have h1 : Real.exp (-2 * N * ε₁ ^ 2 / B₁ ^ 2) ≤ δ / (4 * f ^ 2) := by
    rw [show -2 * (N : ℝ) * ε₁ ^ 2 / B₁ ^ 2 = -(2 * N * ε₁ ^ 2 / B₁ ^ 2) by ring]
    refine key (by positivity) ?_
    rw [one_div_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  have h2 : Real.exp (-2 * m * ε₂ ^ 2 / B₂ ^ 2) ≤ δ / (4 * N * a * f) := by
    rw [show -2 * (m : ℝ) * ε₂ ^ 2 / B₂ ^ 2 = -(2 * m * ε₂ ^ 2 / B₂ ^ 2) by ring]
    refine key (by positivity) ?_
    rw [one_div_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hm
    linarith
  have e1 : 2 * (f : ℝ) ^ 2 * (δ / (4 * f ^ 2)) = δ / 2 := by field_simp; ring
  have e2 : 2 * (N : ℝ) * a * f * (δ / (4 * N * a * f)) = δ / 2 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * f ^ 2),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * N * a * f)]

end CSLibExtTest.Algorithms.Lean.MDP.FittedValueIterationSamples
