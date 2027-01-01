/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.FiniteTimeJumpMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Jump size and finite-time moment growth

An input of size `m ≥ 1` arrives at rate `1/m²`. A unit removal has rate equal to the
current count and is disabled at zero. The growth constants work for every `m`, but the
generator of the power of order `n+2` at zero is `m^n`.
-/

open MeasureTheory
open Domains.Biology.SystemsBiology.FiniteTimeJumpMoments
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

noncomputable section

namespace DomainsTest.Biology.SystemsBiology.FiniteTimeJumpMoments

private def batches (m : ℕ) : StochasticCRN (Fin 1) (Fin 2) where
  network := ⟨![![0], ![1]], ![![m], ![0]]⟩
  propensity := fun j x => ![1 / (m : ℝ) ^ 2, (x 0 : ℝ)] j
  propensity_nonneg := by intro j _; fin_cases j <;> simp
  propensity_eq_zero := by
    intro j x h
    have hx : ¬ (![![0], ![1]] : Fin 2 → Fin 1 → ℕ) j 0 ≤ x 0 := by
      intro hx
      exact h (fun i => by fin_cases i; exact hx)
    fin_cases j <;> simp at hx ⊢
    exact hx

example (m : ℕ) (hm : 1 ≤ m) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 1 → ℕ) (t : ℝ), 0 ≤ t →
      (∫⁻ ω, ENNReal.ofReal (((batches m).path x ω t 0 : ℝ) ^ p) ∂(batches m).inputMeasure) ≤
        ENNReal.ofReal (((x 0 : ℝ) ^ p + 1) * Real.exp (C * t) - 1) := by
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h0 : 0 < (m : ℝ) := zero_lt_one.trans_le h1
  have hl : IsLeast (Set.range (fun _ : Fin 1 => (1 : ℝ))) 1 :=
    ⟨⟨0, rfl⟩, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  obtain ⟨C, hC, h⟩ := finite_time_moment_bound _ hl ![(m : ℝ), -1] 1 (-1) 1 1 0
    one_pos one_pos one_pos le_rfl p hp
  refine ⟨C, hC, ?_⟩
  have hd : 1 / (m : ℝ) ^ 2 * m ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  have hs : 1 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = 1 := by field_simp
  specialize h (batches m)
    (by intro j; fin_cases j <;> simp [batches])
    (by
      intro y
      simp only [Fin.sum_univ_two, Fin.sum_univ_one]
      change 1 / (m : ℝ) ^ 2 * m + (y 0 : ℝ) * (-1) ≤ 1 + (-1) * (1 * (y 0 : ℝ))
      linarith only [hd])
    (by
      intro y
      simp only [Fin.sum_univ_two, Fin.sum_univ_one]
      change (1 / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 + (y 0 : ℝ) * (-1) ^ 2) / 2 ≤
        1 + 1 * (1 * (y 0 : ℝ)) + 0 * (1 * (y 0 : ℝ)) ^ 2
      linarith only [hs, Nat.cast_nonneg (α := ℝ) (y 0)])
  simpa using h

example (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (batches m).generator (fun x => (x 0 : ℝ) ^ (n + 2)) 0 = (m : ℝ) ^ n := by
  have h0 : 0 < (m : ℝ) := by exact_mod_cast hm
  simp [StochasticCRN.generator, StochasticCRN.jump, batches, Fin.sum_univ_two, pow_add]
  field_simp

end DomainsTest.Biology.SystemsBiology.FiniteTimeJumpMoments
