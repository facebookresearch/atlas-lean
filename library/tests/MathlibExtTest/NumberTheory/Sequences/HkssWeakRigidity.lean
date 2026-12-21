/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sequences.HkssWeakRigidity
import Mathlib.Tactic.NormNum

/-! # Tests for weak rigidity of Ulam sequences -/

namespace MathlibExtTest.NumberTheory.Sequences.HkssWeakRigidity

open MetaMathlibExt

-- The first sum is covered, while the gap between the two seeds is excluded.
example : ∃ a b c d : ℕ → ℤ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 2 < n →
    ∀ u : ℕ → ℕ, u 0 = 1 → u 1 = n → StrictMono u →
    (∀ t : ℕ, 2 ≤ t → IsLeast
      {m : ℕ | u (t - 1) < m ∧ ∃! ij : Fin t × Fin t,
        (ij.1 : ℕ) < (ij.2 : ℕ) ∧ u ij.1 + u ij.2 = m}
      (u t)) →
    (∃ i, a i * (n : ℤ) + b i ≤ (↑(n + 1) : ℤ) ∧ ↑(n + 1) ≤ c i * (n : ℤ) + d i) ∧
    (∀ i, ¬ (a i * (n : ℤ) + b i ≤ 2 ∧ 2 ≤ c i * (n : ℤ) + d i)) := by
  obtain ⟨a, b, c, d, h⟩ := hinman_kuca_schlesinger_sheydvasser_weak_rigidity
  obtain ⟨N, hN, h⟩ := h 2 (by norm_num)
  refine ⟨a, b, c, d, N, hN, ?_⟩
  intro n hn hn₂ u h₀ h₁ hmono hgreedy
  have hwindow := h n hn (by omega) u h₀ h₁ hmono hgreedy
  have hp {ij : Fin 2 × Fin 2} (hij : (ij.1 : ℕ) < (ij.2 : ℕ)) :
      ij = ((0 : Fin 2), (1 : Fin 2)) := by
    have hi := ij.1.isLt
    have hj := ij.2.isLt
    apply Prod.ext
    · apply Fin.ext
      change (ij.1 : ℕ) = 0
      omega
    · apply Fin.ext
      change (ij.2 : ℕ) = 1
      omega
  have hsum : u 2 = n + 1 := by
    have hrep : ∃! ij : Fin 2 × Fin 2,
        (ij.1 : ℕ) < (ij.2 : ℕ) ∧ u ij.1 + u ij.2 = u 2 := (hgreedy 2 le_rfl).1.2
    obtain ⟨ij, ⟨hij, hsum⟩, _⟩ := hrep
    rw [hp hij] at hsum
    change u 0 + u 1 = u 2 at hsum
    rw [h₀, h₁] at hsum
    omega
  have hbound₁ : (↑(n + 1) : ℝ) ≤ 2 * n := by
    exact_mod_cast (show n + 1 ≤ 2 * n by omega)
  have hbound₂ : (↑(2 : ℕ) : ℝ) ≤ 2 * n := by
    exact_mod_cast (show 2 ≤ 2 * n by omega)
  refine ⟨(hwindow (n + 1) (by omega) hbound₁).1 ⟨2, hsum⟩, ?_⟩
  intro i hi
  obtain ⟨j, hj⟩ := (hwindow 2 (by decide) hbound₂).2 ⟨i, by simpa using hi⟩
  change u j = 2 at hj
  by_cases hj₀ : j = 0
  · rw [hj₀, h₀] at hj
    omega
  · have hle : u 1 ≤ u j := hmono.monotone (by omega)
    omega

end MathlibExtTest.NumberTheory.Sequences.HkssWeakRigidity
