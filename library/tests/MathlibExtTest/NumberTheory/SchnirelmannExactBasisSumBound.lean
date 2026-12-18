/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchnirelmannExactBasisSumBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Pointwise
open MathlibExt.NumberTheory.SchnirelmannBasisSumErdosProblem35Wanted

example : schnirelmannExactBasisSumBound := schnirelmannExactBasisSumBound_holds

-- Use the exact basis of order one without assuming that `A` contains `0`.
open Classical in
example (A : Set ℕ) :
    schnirelmannDensity A + schnirelmannDensity A * (1 - schnirelmannDensity A) ≤
      schnirelmannDensity (A + (Set.univ : Set ℕ)) := by
  have h := schnirelmannExactBasisSumBound_holds Set.univ 1 (Set.mem_univ 0)
    (fun n => ⟨fun _ => n, fun _ => Set.mem_univ _, by simp⟩) A
  simpa only [Nat.cast_one, div_one] using h

-- An exact basis of order zero is impossible: it cannot represent `1`.
example (B : Set ℕ) :
    ¬ (∀ n : ℕ, ∃ x : Fin 0 → ℕ, (∀ i, x i ∈ B) ∧ n = ∑ i, x i) := by
  intro h
  obtain ⟨x, _, hx⟩ := h 1
  simp at hx

private def evenOrOne : Set ℕ := {n | n % 2 = 0 ∨ n = 1}

private def odds : Set ℕ := {n | n % 2 = 1}

private lemma basisTwo (n : ℕ) :
    ∃ x : Fin 2 → ℕ, (∀ i, x i ∈ evenOrOne) ∧ n = ∑ i, x i := by
  let x (i : Fin 2) := if i = 0 then n - n % 2 else n % 2
  use x
  constructor
  · intro i
    change x i % 2 = 0 ∨ x i = 1
    by_cases hi : i = 0
    · left
      dsimp [x]
      rw [ite_eq_left hi]
      omega
    · dsimp [x]
      rw [ite_eq_right hi]
      omega
  · simp [x, Fin.sum_univ_two]
    omega

-- A genuine order-two basis and an input of density 1/2 that omits zero.
open Classical in
example : (5 / 8 : ℝ) ≤ schnirelmannDensity (odds + evenOrOne) := by
  have h := schnirelmannExactBasisSumBound_holds evenOrOne 2 (Or.inl rfl) basisTwo odds
  have hd : schnirelmannDensity odds = (2 : ℝ)⁻¹ := by
    calc
      schnirelmannDensity odds = schnirelmannDensity {n : ℕ | n % 2 = 1} :=
        schnirelmannDensity_congr' (fun _ _ => Iff.rfl)
      _ = (2 : ℝ)⁻¹ := schnirelmannDensity_setOfPred_mod_eq_one (m := 2) (by decide)
  rw [hd] at h
  norm_num at h
  exact h

-- Independently, every positive natural belongs to the resulting sumset.
open Classical in
example : schnirelmannDensity (odds + evenOrOne) = 1 := by
  apply schnirelmannDensity_eq_one_iff.2
  intro n hn
  have hn₀ : n ≠ 0 := hn
  by_cases h : n % 2 = 1
  · exact Set.mem_add.2 ⟨n, h, 0, Or.inl rfl, Nat.add_zero n⟩
  · have he : n - 1 ∈ odds := by
      change (n - 1) % 2 = 1
      omega
    exact Set.mem_add.2 ⟨n - 1, he, 1, Or.inr rfl, by omega⟩
