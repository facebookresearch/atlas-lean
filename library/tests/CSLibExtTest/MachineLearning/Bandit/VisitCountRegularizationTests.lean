/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.VisitCountRegularization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# Tests for the visit counts of a regularized selection rule

* One action: the target is the point mass at that action.
* Equal action values: the target is the prior, and visit counts that start at zero follow the
  prior within `(K - 1) / (K + N)` from below and `1 / (K + N)` from above.
* The exploration factor `c √(K + N)` with `c > 0`, from counts at zero: the cumulative regret is at
  most `c √(K + N)`.
* AlphaZero's exploration factor `c √N` with `c > 0`, from `N₀ = K` with `C = K`: the cumulative
  regret is at most `c √N + K ∑ a, (max q - q a)`.
-/

open Finset Cslib.MachineLearning.Bandit.VisitCountRegularization

namespace CSLibExtTest.MachineLearning.Bandit.VisitCountRegularization

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- **One action.** With a single action, the target is the point mass. -/
theorem one_action_target {ρ q : Unit → ℝ} {g : ℕ → ℝ} {n : ℕ → Unit → ℕ} {N₀ : ℕ}
    (hρ : ∀ a, 0 < ρ a) (hρ1 : ∑ a, ρ a = 1)
    (hg : ∀ N, N₀ ≤ N → 0 < g N ∧ g N ≤ g (N + 1) ∧
      g (N + 1) / (Fintype.card Unit + (N + 1 : ℕ)) ≤ g N / (Fintype.card Unit + N))
    (hn₀ : ∑ a, n N₀ a = N₀)
    (hstep : ∀ N, N₀ ≤ N → ∃ b, (∀ a, q a + g N * ρ a / (1 + n N a) ≤
        q b + g N * ρ b / (1 + n N b)) ∧ ∀ a, n (N + 1) a = n N a + if a = b then 1 else 0) :
    ∃ α : ℕ → ℝ, ∀ N, N₀ ≤ N → target ρ q (g N) (α N) N () = 1 := by
  obtain ⟨α, h1, -⟩ := visit_counts_near_regularized_target hρ hρ1 hg hn₀ hstep
  refine ⟨α, fun N hN => ?_⟩
  have h := (h1 N hN).2.2.2.2
  rwa [Fintype.sum_unique] at h

/-- **Equal action values.** If all actions have the same value, the target is the prior, and
visit counts that start at zero follow the prior: for every `N` and `a`,
`-(K - 1) / (K + N) ≤ (1 + n_N(a)) / (K + N) - ρ(a) ≤ 1 / (K + N)`. -/
theorem equal_values {ρ q : A → ℝ} {g : ℕ → ℝ} {n : ℕ → A → ℕ} {q₀ : ℝ} (hq : ∀ a, q a = q₀)
    (hρ : ∀ a, 0 < ρ a) (hρ1 : ∑ a, ρ a = 1)
    (hg : ∀ N, 0 < g N ∧ g N ≤ g (N + 1) ∧
      g (N + 1) / (Fintype.card A + (N + 1 : ℕ)) ≤ g N / (Fintype.card A + N))
    (hn₀ : ∀ a, n 0 a = 0)
    (hstep : ∀ N, ∃ b, (∀ a, q a + g N * ρ a / (1 + n N a) ≤
        q b + g N * ρ b / (1 + n N b)) ∧ ∀ a, n (N + 1) a = n N a + if a = b then 1 else 0)
    (N : ℕ) (a : A) :
    -((Fintype.card A - 1) / (Fintype.card A + N)) ≤
        (1 + n N a) / (Fintype.card A + N) - ρ a ∧
      (1 + n N a) / (Fintype.card A + N) - ρ a ≤ 1 / (Fintype.card A + N) := by
  have hsum0 : ∑ a, n 0 a = 0 := by simp [hn₀]
  obtain ⟨α, h1, h2⟩ := visit_counts_near_regularized_target (N₀ := 0) hρ hρ1
    (fun N _ => hg N) hsum0 (fun N _ => hstep N)
  have hKN : ∀ N : ℕ, (0 : ℝ) < Fintype.card A + N := fun N => by
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  -- The target is the prior.
  have ht : ∀ N a, target ρ q (g N) (α N) N a = ρ a := by
    intro N a
    obtain ⟨hα, hs, -⟩ := h1 N (Nat.zero_le N)
    simp only [hq] at hα hs
    have hd : 0 < α N - q₀ := by
      obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
      linarith [hα a₀]
    have e : g N / (α N - q₀) = Fintype.card A + N := by
      rw [← hs, ← sum_div, ← mul_sum, hρ1, mul_one]
    unfold target
    rw [hq a]
    have := (hKN N).ne'
    rw [mul_comm (g N), mul_div_assoc, mul_comm ((Fintype.card A : ℝ) + N), ← div_div, e,
      div_self this, mul_one]
  have hC : ∀ a, (n 0 a : ℝ) ≤ (Fintype.card A + (0 : ℕ)) * target ρ q (g 0) (α 0) 0 a + 0 :=
    fun a => by
      rw [hn₀ a, ht 0 a]
      have := hρ a
      have := hKN 0
      push_cast
      positivity
  obtain ⟨hb, -⟩ := h2 0 le_rfl hC N (Nat.zero_le N)
  obtain ⟨-, hlow, hup, -⟩ := hb a
  rw [ht N a] at hlow hup
  simp only [add_zero, mul_one] at hlow hup
  exact ⟨hlow, hup⟩

/-- **The exploration factor `c √(K + N)`.** For visit counts that start at zero and follow the
rule with `g(N) = c √(K + N)`, `c > 0`, the cumulative regret is at most `c √(K + N)`. -/
theorem sqrt_regret {ρ q : A → ℝ} {n : ℕ → A → ℕ} {c : ℝ} (hc : 0 < c) (hρ : ∀ a, 0 < ρ a)
    (hρ1 : ∑ a, ρ a = 1) (hn₀ : ∀ a, n 0 a = 0)
    (hstep : ∀ N : ℕ, ∃ b, (∀ a, q a + c * √(Fintype.card A + N) * ρ a / (1 + n N a) ≤
        q b + c * √(Fintype.card A + N) * ρ b / (1 + n N b)) ∧
      ∀ a, n (N + 1) a = n N a + if a = b then 1 else 0) (N : ℕ) :
    ∑ a, (n N a : ℝ) * (univ.sup' univ_nonempty q - q a) ≤ c * √(Fintype.card A + N) := by
  set g : ℕ → ℝ := fun N => c * √(Fintype.card A + N) with hgdef
  have hKN : ∀ N : ℕ, (0 : ℝ) < Fintype.card A + N := fun N => by
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  have hg : ∀ N, 0 < g N ∧ g N ≤ g (N + 1) ∧
      g (N + 1) / (Fintype.card A + (N + 1 : ℕ)) ≤ g N / (Fintype.card A + N) := by
    intro N
    have hle : (Fintype.card A : ℝ) + N ≤ Fintype.card A + (N + 1 : ℕ) := by push_cast; linarith
    have hs : ∀ x : ℝ, 0 < x → c * √x / x = c / √x := fun x hx => by
      have h1 := Real.sqrt_pos.2 hx
      have h2 := Real.mul_self_sqrt hx.le
      field_simp
      linarith
    refine ⟨mul_pos hc (Real.sqrt_pos.2 (hKN N)),
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hc.le, ?_⟩
    simp only [hgdef]
    rw [hs _ (hKN (N + 1)), hs _ (hKN N)]
    exact div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 (hKN N)) (Real.sqrt_le_sqrt hle)
  have hsum0 : ∑ a, n 0 a = 0 := by simp [hn₀]
  obtain ⟨α, h1, h2⟩ := visit_counts_near_regularized_target (N₀ := 0) hρ hρ1
    (fun N _ => hg N) hsum0 (fun N _ => hstep N)
  have hC : ∀ a, (n 0 a : ℝ) ≤ (Fintype.card A + (0 : ℕ)) * target ρ q (g 0) (α 0) 0 a + 0 :=
    fun a => by
      have h0 := mul_nonneg (hKN 0).le ((h1 0 le_rfl).2.2.2.1 a).le
      rw [hn₀ a, add_zero]
      exact_mod_cast h0
  have h := (h2 0 le_rfl hC N (Nat.zero_le N)).2
  simpa using h

/-- **AlphaZero's exploration factor `c √N`.** For `c > 0` it satisfies the assumptions from `N₀ =
K`, and then `C = K` bounds the excess of the counts over their targets, so the cumulative regret is
at most `c √N + K ∑ a, (max q - q a)` for every `N ≥ K`. -/
theorem alphazero_regret {ρ q : A → ℝ} {n : ℕ → A → ℕ} {c : ℝ} (hc : 0 < c)
    (hρ : ∀ a, 0 < ρ a) (hρ1 : ∑ a, ρ a = 1) (hn₀ : ∑ a, n (Fintype.card A) a = Fintype.card A)
    (hstep : ∀ N, Fintype.card A ≤ N → ∃ b, (∀ a, q a + c * √N * ρ a / (1 + n N a) ≤
        q b + c * √N * ρ b / (1 + n N b)) ∧
      ∀ a, n (N + 1) a = n N a + if a = b then 1 else 0) (N : ℕ) (hN : Fintype.card A ≤ N) :
    ∑ a, (n N a : ℝ) * (univ.sup' univ_nonempty q - q a) ≤
      c * √N + Fintype.card A * ∑ a, (univ.sup' univ_nonempty q - q a) := by
  set K := Fintype.card A with hK
  have hK1 : 1 ≤ K := Fintype.card_pos
  set g : ℕ → ℝ := fun N => c * √N with hgdef
  have hKN : ∀ N : ℕ, (0 : ℝ) < K + N := fun N => by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    positivity
  have hg : ∀ N, K ≤ N → 0 < g N ∧ g N ≤ g (N + 1) ∧
      g (N + 1) / ((K : ℝ) + (N + 1 : ℕ)) ≤ g N / (K + N) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hK1.trans hN
    have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hN
    refine ⟨mul_pos hc (Real.sqrt_pos.2 (by linarith)),
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) hc.le, ?_⟩
    simp only [hgdef]
    rw [div_le_div_iff₀ (hKN (N + 1)) (hKN N)]
    push_cast
    -- `√(N + 1) (K + N) ≤ √N (K + N + 1)`, by squaring.
    have hsq : (N + 1 : ℝ) * (K + N) ^ 2 ≤ N * (K + N + 1) ^ 2 := by
      have : (K : ℝ) ^ 2 ≤ N ^ 2 + N := by nlinarith
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith),
      Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith
  obtain ⟨α, h1, h2⟩ := visit_counts_near_regularized_target (N₀ := K) hρ hρ1 hg hn₀ hstep
  have hC : ∀ a, (n K a : ℝ) ≤ (K + (K : ℕ)) * target ρ q (g K) (α K) K a + K := fun a => by
    have hle : n K a ≤ K := by
      have h := single_le_sum (f := fun b => n K b) (fun b _ => Nat.zero_le _) (mem_univ a)
      rw [hn₀] at h
      exact h
    have h0 : (0 : ℝ) ≤ (K + (K : ℕ)) * target ρ q (g K) (α K) K a :=
      mul_nonneg (hKN K).le ((h1 K le_rfl).2.2.2.1 a).le
    have : (n K a : ℝ) ≤ K := by exact_mod_cast hle
    linarith
  exact (h2 K (Nat.cast_nonneg K) hC N hN).2

end CSLibExtTest.MachineLearning.Bandit.VisitCountRegularization
