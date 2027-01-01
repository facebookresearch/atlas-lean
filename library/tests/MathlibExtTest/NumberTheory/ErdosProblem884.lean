/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ErdosProblem884
import MathlibExt.NumberTheory.ErdosProblem884.BlockSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Finite checks for reciprocal divisor-gap sums

The divisors of twelve rule out the particular proposed constant one. The block `{37, 41}`
checks a nontrivial budget bound for its product.
-/

namespace MathlibExtTest.NumberTheory.ErdosProblem884

private def twelveDivs : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 12]

example : StrictMono twelveDivs ∧ (∀ k, twelveDivs k ∣ 12) ∧
    ∀ m : ℕ, m ∣ 12 → ∃ k, twelveDivs k = m := by
  refine ⟨?_, by decide, ?_⟩
  · change ∀ i j : Fin 6, i < j → twelveDivs i < twelveDivs j
    decide
  · have hfinite : ∀ j : Fin 13, j.val ∣ 12 → ∃ k, twelveDivs k = j.val := by decide
    intro m hm
    exact hfinite ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm

example :
    (∑ i : Fin 6, ∑ j : Fin 6, if i < j then
      (1 : ℝ) / ((twelveDivs j - twelveDivs i : ℕ) : ℝ) else 0) = 24593 / 3960 ∧
    (∑ i : Fin 6, ∑ j : Fin 6, if j.val = i.val + 1 then
      (1 : ℝ) / ((twelveDivs j - twelveDivs i : ℕ) : ℝ) else 0) = 11 / 3 := by
  have h0 : twelveDivs 0 = 1 := rfl
  have h1 : twelveDivs 1 = 2 := rfl
  have h2 : twelveDivs 2 = 3 := rfl
  have h3 : twelveDivs 3 = 4 := rfl
  have h4 : twelveDivs 4 = 6 := rfl
  have h5 : twelveDivs 5 = 12 := rfl
  simp only [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  norm_num [Fin.lt_def]

open MathlibExt.NumberTheory.ReciprocalDivisorGaps

private def twoPrimes : PrimeBlock 1 where
  primes := {37, 41}
  k := 1
  D := 4
  L := 4
  hk := by decide
  hD := by decide
  hL := by decide
  card := by decide
  prime := by simp; decide
  large := by simp
  mesh := by simp

example : twoPrimes.whole = 1517 := by decide

example : budget (1517 : ℕ).divisors ≤ 9 / 16 := by
  have h := twoPrimes.budget_step (by decide)
  change budget (1517 : ℕ).divisors ≤ budget (1 : ℕ).divisors +
    (1 : ℕ).divisors.card * ((1 + (4 : ℝ)⁻¹) ^ 2 - 1) at h
  calc
    _ ≤ _ := h
    _ = (9 / 16 : ℝ) := by norm_num [budget, charge, weight]

example : ¬ MathlibExt.NumberTheory.ErdosProblem884Wanted.Statement :=
  MathlibExt.NumberTheory.ErdosProblem884Wanted.Statement_refuted

end MathlibExtTest.NumberTheory.ErdosProblem884
