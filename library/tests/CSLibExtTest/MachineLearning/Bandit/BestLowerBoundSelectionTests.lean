/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.BestLowerBoundSelection

/-!
# Tests for choosing a model by the best lower bound on its reward

* One model: it is never dropped, and the exploitation phase loses at most `3 b N + τ ρ`.
* Two models, the wrong one first with the larger lower bound `1` and rewards `0`, the right one
  with lower bound `1/2` and rewards `1/2 = ρ`, widths `0` and `τ = 1`: the wrong model is dropped
  after one step, and the loss is at most `2 τ ρ = 1` whatever `N`.
* Width `0` for the right model: the loss does not grow with `N`.
* One model with rewards `0`, `ρ = b = 1`, `N = 8` steps and the exploration length
  `τ = ⌈8^{2/3}⌉ = 4`: with `C = 2` the three bounds on the stage are `32`, `32` and `34`.
-/

namespace CSLibExtTest.MachineLearning.BestLowerBoundSelection

open Finset Cslib.MachineLearning.BestLowerBoundSelection

/-- One model: it is never dropped, and the exploitation phase loses at most `3 b N + τ ρ`. -/
example (m b : Fin 1 → ℝ) (x : Fin 1 → ℕ → ℝ) (hx : ∀ j t, 0 ≤ x j t) {τ N : ℕ} (hτ : 1 ≤ τ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hm : |m 0 - ρ| ≤ b 0)
    (hgood : ∀ s : ℕ, τ ≤ s → s ≤ N → s * (ρ - b 0) ≤ ∑ t ∈ range s, x 0 t) :
    (∀ n < N, (selectionState (fun j ↦ m j - 2 * b j) x τ n).1 = 0) ∧
    ∑ n ∈ range N, (ρ - x (Fin.ofNat 1 (selectionState (fun j ↦ m j - 2 * b j) x τ n).1)
      (selectionState (fun j ↦ m j - 2 * b j) x τ n).2) ≤ 3 * b 0 * N + τ * ρ := by
  have h := best_lower_bound_exploitation_loss m b x hx hτ hρ 0
    (fun j _ ↦ by rw [Subsingleton.elim j 0]) hm hgood
  refine ⟨fun n hn ↦ Nat.le_zero.1 ((h.1 n hn).1), ?_⟩
  simpa using h.2

-- The two models: the wrong one first, with the larger lower bound and rewards `0`.
private noncomputable def m2 : Fin 2 → ℝ := ![1, 1 / 2]

-- Both widths are `0`.
private def b2 : Fin 2 → ℝ := ![0, 0]

-- The wrong model gives `0`, the right one `1/2`.
private noncomputable def x2 : Fin 2 → ℕ → ℝ := fun j _ ↦ if j = 0 then 0 else 1 / 2

/-- Two models, the wrong one first with the larger lower bound: it is dropped after one step. -/
example : selectionState (fun j ↦ m2 j - 2 * b2 j) x2 1 1 = (1, 0) := by
  simp [selectionState, m2, b2, x2]

/-- Two models, the wrong one first with the larger lower bound: the loss is at most `1` for
every number `N` of steps. -/
example (N : ℕ) :
    ∑ n ∈ range N, (1 / 2 - x2 (Fin.ofNat 2 (selectionState (fun j ↦ m2 j - 2 * b2 j) x2 1 n).1)
      (selectionState (fun j ↦ m2 j - 2 * b2 j) x2 1 n).2) ≤ 1 := by
  have h := (best_lower_bound_exploitation_loss (N := N) m2 b2 x2 (fun j t ↦ by
      unfold x2; split_ifs <;> norm_num) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) 1
    (fun j _ ↦ by fin_cases j <;> norm_num [m2, b2]) (by norm_num [m2, b2])
    (fun s _ _ ↦ by simp [x2, b2])).2
  exact h.trans (by norm_num [b2])

/-- Width `0` for the right model: the exploitation phase loses at most `J τ ρ`, whatever `N`. -/
example {J : ℕ} [NeZero J] (m b : Fin J → ℝ) (x : Fin J → ℕ → ℝ) (hx : ∀ j t, 0 ≤ x j t)
    {τ N : ℕ} (hτ : 1 ≤ τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (star : Fin J) (hb : b star = 0)
    (hstar : ∀ j ≤ star, m star - 2 * b star ≤ m j - 2 * b j) (hm : |m star - ρ| ≤ b star)
    (hgood : ∀ s : ℕ, τ ≤ s → s ≤ N → s * (ρ - b star) ≤ ∑ t ∈ range s, x star t) :
    ∑ n ∈ range N, (ρ - x (Fin.ofNat J (selectionState (fun j ↦ m j - 2 * b j) x τ n).1)
      (selectionState (fun j ↦ m j - 2 * b j) x τ n).2) ≤ J * τ * ρ := by
  have h := (best_lower_bound_exploitation_loss m b x hx hτ hρ star hstar hm hgood).2
  rw [hb] at h
  simpa using h

/-- One model with rewards `0`, `ρ = b = 1`, `N = 8` and `τ = ⌈8^{2/3}⌉ = 4`: the loss of the stage
is at most `32`, and with `C = 2` the bound with the exploration length is `34`. -/
example :
    let q := selectionState (J := 1) (fun _ ↦ (1 : ℝ) - 2 * 1) (fun _ _ ↦ 0) 4
    let loss := (∑ _j : Fin 1, ∑ _t ∈ range 4, ((1 : ℝ) - 0)) +
      ∑ n ∈ range 8, ((1 : ℝ) - (fun (_ : Fin 1) (_ : ℕ) ↦ (0 : ℝ)) (Fin.ofNat 1 (q n).1) (q n).2)
    loss ≤ 32 ∧ loss ≤ 34 := by
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨h1, h2⟩ := best_lower_bound_selection_loss (J := 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (τ := 4) (N := 8) (by norm_num)
    (zero_le_one (α := ℝ)) 0 (fun _ _ ↦ le_rfl) (by norm_num) (fun s _ _ ↦ by simp)
  obtain ⟨-, h3⟩ := h2 2 le_rfl (by rw [hs]; norm_num)
  have h4 := h3 (by norm_num) (by
    rw [show (((8 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 8 by norm_num, h8]
    norm_num)
  refine ⟨h1.trans (by norm_num), h4.trans (le_of_eq ?_)⟩
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num, h8]
  norm_num

end CSLibExtTest.MachineLearning.BestLowerBoundSelection
