/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MultiplayerZeroDeterminantGroupPayoffs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.MultiplayerZeroDeterminantGroupPayoffs`

* With equal baselines `l` and slopes `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, the theorem gives
  every player the payoff `l`, as part 2 of
  `MultiplayerZeroDeterminantStrategy.zeroDeterminant_payoff_relations` does.
* For three players with slope `1/2`, `κ = 1/2`.
* Two players with slope `0` and baselines `l 0` and `l 1` get `π 0 = l 1` and `π 1 = l 0`: each
  sets the other's payoff to its own baseline.
-/

open Finset Filter Topology
open Domains.Biology.Ecology.IteratedMultiplayerDilemma
open Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
open Domains.Biology.Ecology.MultiplayerZeroDeterminantGroupPayoffs

example {n : ℕ} (hn : 2 ≤ n) (a b : ℕ → ℝ) (p : Fin n → Bool → ℕ → ℝ) (l s : ℝ)
    (φ : Fin n → ℝ) (hp : ∀ i, IsZeroDeterminant n a b (p i) l s (φ i)) (hs₁ : s ≠ 1)
    (hs₂ : ((n : ℝ) - 1) * s ≠ -1) (σ : Fin n → Strategy n) (hσ : ∀ i, IsMemoryOne i (p i) (σ i))
    (π : Fin n → ℝ) (hπ : ∀ i, Tendsto (fun N => meanPayoff a b σ N i) atTop (𝓝 (π i)))
    (i : Fin n) : π i = l := by
  have h := zeroDeterminant_group_payoffs hn a b p (fun _ => l) (fun _ => s) φ hp (fun _ => hs₂) σ
    hσ π hπ
  simp only at h
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd : 1 + ((n : ℝ) - 1) * s ≠ 0 := fun h => hs₂ (by linarith)
  have hκ : ((n : ℝ) - 1) * (1 - s) / (1 + ((n : ℝ) - 1) * s) ≠ 0 :=
    div_ne_zero (mul_ne_zero hn1 (sub_ne_zero.2 (Ne.symm hs₁))) hd
  have hsum : ∑ _j : Fin n, ((n : ℝ) - 1) * (1 - s) / (1 + ((n : ℝ) - 1) * s) ≠ 0 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero hn0 hκ
  rw [(h.2 hsum).2 i]
  set K := ∑ _j : Fin n, ((n : ℝ) - 1) * (1 - s) / (1 + ((n : ℝ) - 1) * s) with hK
  have hW : ∑ _j : Fin n, ((n : ℝ) - 1) * (1 - s) / (1 + ((n : ℝ) - 1) * s) * l = K * l := by
    rw [hK, sum_mul]
  rw [hW, mul_div_assoc, mul_div_cancel_left₀ _ hsum]
  ring

example : ((3 : ℝ) - 1) * (1 - 1 / 2) / (1 + ((3 : ℝ) - 1) * (1 / 2)) = 1 / 2 := by
  norm_num

example (a b : ℕ → ℝ) (p : Fin 2 → Bool → ℕ → ℝ) (l φ : Fin 2 → ℝ)
    (hp : ∀ i, IsZeroDeterminant 2 a b (p i) (l i) 0 (φ i)) (σ : Fin 2 → Strategy 2)
    (hσ : ∀ i, IsMemoryOne i (p i) (σ i)) (π : Fin 2 → ℝ)
    (hπ : ∀ i, Tendsto (fun N => meanPayoff a b σ N i) atTop (𝓝 (π i))) :
    π 0 = l 1 ∧ π 1 = l 0 := by
  have h := zeroDeterminant_group_payoffs le_rfl a b p l (fun _ => 0) φ hp (fun _ => by norm_num)
    σ hσ π hπ
  simp only at h
  have hsum : ∑ _j : Fin 2, ((2 : ℕ) - 1 : ℝ) * (1 - 0) / (1 + ((2 : ℕ) - 1 : ℝ) * 0) ≠ 0 := by
    norm_num
  obtain ⟨-, h2⟩ := h.2 hsum
  simp only [Fin.sum_univ_two] at h2
  norm_num at h2
  obtain ⟨h20, h21⟩ := h2
  constructor
  · rw [h20]
    ring
  · rw [h21]
    ring
