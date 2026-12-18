/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for equal prime multiples in dense sets

The refutation supplies nonempty counterexamples beyond every bound.
Concrete sets verify that the interval and density hypotheses allow both the absence
and the presence of a triple of equal multiples by distinct primes.
-/

namespace MathlibExtTest.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537

open MathlibExt.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537Wanted

example : ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ N : ℕ, B < N ∧ ∃ A : Finset ℕ,
    A.Nonempty ∧ A ⊆ Finset.Icc 1 N ∧ ε * N ≤ (A.card : ℝ) ∧
    ¬ ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        a₁ * p₁ = a₂ * p₂ ∧ a₂ * p₂ = a₃ * p₃ := by
  have h := denseSetHasPrimeMultipleTriple_refuted
  unfold denseSetHasPrimeMultipleTriple at h
  obtain ⟨ε, hε⟩ := not_forall.mp h
  obtain ⟨hεpos, hεfail⟩ := not_imp.mp hε
  refine ⟨ε, hεpos, fun B => ?_⟩
  obtain ⟨N, hN⟩ := not_forall.mp (not_exists.mp hεfail (B + 1))
  obtain ⟨hNle, hNfail⟩ := not_imp.mp hN
  obtain ⟨A, hA⟩ := not_forall.mp hNfail
  obtain ⟨hsubset, hA⟩ := not_imp.mp hA
  obtain ⟨hcard, hnot⟩ := not_imp.mp hA
  refine ⟨N, by omega, A, Finset.card_pos.mp ?_, hsubset, hcard, hnot⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact_mod_cast (mul_pos hεpos hNpos).trans_le hcard

example : ({5, 7, 11, 13, 17} : Finset ℕ) ⊆ Finset.Icc 1 17 ∧
    (1 / 4 : ℝ) * 17 ≤ ({5, 7, 11, 13, 17} : Finset ℕ).card ∧
    ¬ ∃ a₁ ∈ ({5, 7, 11, 13, 17} : Finset ℕ),
      ∃ a₂ ∈ ({5, 7, 11, 13, 17} : Finset ℕ),
      ∃ a₃ ∈ ({5, 7, 11, 13, 17} : Finset ℕ), ∃ p₁ p₂ p₃ : ℕ,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          a₁ * p₁ = a₂ * p₂ ∧ a₂ * p₂ = a₃ * p₃ := by
  refine ⟨by decide, by norm_num, ?_⟩
  rintro ⟨a₁, ha₁, a₂, _, a₃, _, p₁, p₂, p₃,
    hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃, he₁₂, he₂₃⟩
  have ha₁prime : a₁.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
    rcases ha₁ with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hd₂ : p₂ ∣ a₁ :=
    ((Nat.coprime_primes hp₂ hp₁).mpr h₁₂.symm).dvd_of_dvd_mul_right
      (he₁₂.symm ▸ dvd_mul_left p₂ a₂)
  have hd₃ : p₃ ∣ a₁ :=
    ((Nat.coprime_primes hp₃ hp₁).mpr h₁₃.symm).dvd_of_dvd_mul_right
      ((he₁₂.trans he₂₃).symm ▸ dvd_mul_left p₃ a₃)
  exact h₂₃ (((Nat.prime_dvd_prime_iff_eq hp₂ ha₁prime).mp hd₂).trans
    ((Nat.prime_dvd_prime_iff_eq hp₃ ha₁prime).mp hd₃).symm)

example : ({143, 187, 221} : Finset ℕ) ⊆ Finset.Icc 1 221 ∧
    (1 / 100 : ℝ) * 221 ≤ ({143, 187, 221} : Finset ℕ).card ∧
    ∃ a₁ ∈ ({143, 187, 221} : Finset ℕ), ∃ a₂ ∈ ({143, 187, 221} : Finset ℕ),
      ∃ a₃ ∈ ({143, 187, 221} : Finset ℕ), ∃ p₁ p₂ p₃ : ℕ,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          a₁ * p₁ = a₂ * p₂ ∧ a₂ * p₂ = a₃ * p₃ := by
  refine ⟨by decide, by norm_num, 221, by simp, 187, by simp, 143, by simp, 11, 13, 17, ?_⟩
  norm_num

end MathlibExtTest.NumberTheory.PrimeMultipleTripleDenseSetErdosProblem537
