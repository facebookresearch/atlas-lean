/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumericalSemigroupsKthPowersFrobeniusNumberPowersIsBigO
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for Frobenius bounds for semigroups of powers

For squares and cubes with `ε = 1/2`, every tail starting at `m + 2` has a Frobenius number
bounded uniformly by a constant times `(m + 1)^(k + 1/2)`. Consecutive powers establish
existence, so these applications are non-vacuous for every `m`.

Source: Fabián Arias, Jerson Borja and Jaider Terán, *A Note on Numerical Semigroups Generated
by k-th Powers*, INTEGERS 25 (2025), Article A11, Theorem 2 (`integers-2025-A11-thm-2`).
-/

namespace MathlibExtTest.NumberTheory.NumericalSemigroupsKthPowersFrobeniusNumberPowersIsBigO

private lemma shifted_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ m : ℕ, ∃ F : ℕ,
      FrobeniusNumber F ((fun i => i ^ k) '' Set.Ici (m + 2)) ∧
        (F : ℝ) ≤ K * ((m + 1 : ℕ) : ℝ) ^ ((k : ℝ) + 1 / 2) := by
  obtain ⟨K, hK⟩ := MetaMathlibExt.frobeniusNumber_powers_isBigO k hk (1 / 2) (by norm_num)
  let C : ℝ := max K 0
  let p : ℝ := (k : ℝ) + 1 / 2
  have hC : 0 ≤ C := le_max_right _ _
  have hp : 0 ≤ p := by dsimp [p]; positivity
  refine ⟨C * (2 : ℝ) ^ p, fun m => ?_⟩
  have hd₁ : Nat.setGcd ((fun i => i ^ k) '' Set.Ici (m + 2)) ∣ (m + 2) ^ k :=
    Nat.setGcd_dvd_of_mem ⟨m + 2, by simp, rfl⟩
  have hd₂ : Nat.setGcd ((fun i => i ^ k) '' Set.Ici (m + 2)) ∣ (m + 3) ^ k :=
    Nat.setGcd_dvd_of_mem ⟨m + 3, by simp, rfl⟩
  have hcop : Nat.Coprime (m + 2) (m + 3) := by
    change Nat.Coprime (m + 2) ((m + 2) + 1)
    simp
  have hgcd : Nat.setGcd ((fun i => i ^ k) '' Set.Ici (m + 2)) = 1 := by
    apply Nat.dvd_one.mp
    simpa [(hcop.pow k k).gcd_eq_one] using Nat.dvd_gcd hd₁ hd₂
  have hnot : 1 ∉ ((fun i => i ^ k) '' Set.Ici (m + 2)) := by
    rintro ⟨i, hi, heq⟩
    change i ^ k = 1 at heq
    have hi' : m + 2 ≤ i := Set.mem_Ici.mp hi
    have hpow := Nat.le_self_pow (by omega : k ≠ 0) i
    omega
  obtain ⟨F, hF⟩ := exists_frobeniusNumber_iff.mpr ⟨hgcd, hnot⟩
  refine ⟨F, hF, ?_⟩
  calc
    (F : ℝ) ≤ K * ((m + 2 : ℕ) : ℝ) ^ p := hK (m + 2) (by omega) F hF
    _ ≤ C * ((m + 2 : ℕ) : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    _ ≤ C * (2 * ((m + 1 : ℕ) : ℝ)) ^ p := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hp
    _ = (C * (2 : ℝ) ^ p) * ((m + 1 : ℕ) : ℝ) ^ p := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

example : ∃ K : ℝ, ∀ m : ℕ, ∃ F : ℕ,
    FrobeniusNumber F ((fun i => i ^ 2) '' Set.Ici (m + 2)) ∧
      (F : ℝ) ≤ K * ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) + 1 / 2) :=
  shifted_bound 2 (by decide)

example : ∃ K : ℝ, ∀ m : ℕ, ∃ F : ℕ,
    FrobeniusNumber F ((fun i => i ^ 3) '' Set.Ici (m + 2)) ∧
      (F : ℝ) ≤ K * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) + 1 / 2) :=
  shifted_bound 3 (by decide)

end MathlibExtTest.NumberTheory.NumericalSemigroupsKthPowersFrobeniusNumberPowersIsBigO
