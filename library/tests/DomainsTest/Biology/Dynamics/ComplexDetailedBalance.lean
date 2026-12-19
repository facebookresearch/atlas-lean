/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ComplexDetailedBalance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for formal, complex and detailed balance -/

namespace DomainsTest.Biology.Dynamics.ComplexDetailedBalance

open Domains.Biology.Dynamics.ComplexDetailedBalance

private def pairY (i : Fin 2) (_ : Fin 1) : ℕ := ![0, 1] i

private noncomputable def pairRates : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![1, 0]]

private theorem pairRates_reversible : IsReversibleRates pairRates := by
  refine (isReversibleRates_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [pairRates]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pairRates]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pairRates]

-- At concentration 2, the two opposite fluxes are both 2, and at each vertex
-- the incoming and outgoing sums are 2. With two vertices there is no simple cycle.
private theorem pair_detailed : IsDetailedBalanced pairY pairRates := by
  refine (isDetailedBalanced_iff _ _).mpr ⟨fun _ => 2, fun _ => by norm_num, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pairRates, pairY, monomial_eq_prod, Fin.prod_univ_one]

example : IsComplexBalanced pairY pairRates := by
  refine (isComplexBalanced_iff _ _).mpr ⟨fun _ => 2, fun _ => by norm_num, ?_⟩
  intro i
  fin_cases i <;> norm_num [pairRates, pairY, Fin.sum_univ_two, monomial_eq_prod, Fin.prod_univ_one]

example : IsFormallyBalanced pairRates := by
  refine (isFormallyBalanced_iff _).mpr fun m v hv _ => ?_
  have h := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at h
  omega

example : IsFormallyBalanced pairRates ∧ IsComplexBalanced pairY pairRates :=
  (isFormallyBalanced_and_isComplexBalanced_iff_isDetailedBalanced pairY pairRates_reversible).mpr
    pair_detailed

private def triangleY (_ : Fin 3) (_ : Fin 1) : ℕ := 1

private noncomputable def triangleRates : Fin 3 → Fin 3 → ℝ :=
  ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

-- At concentration 1 all monomials are 1: every inflow and outflow is 3.
example : IsComplexBalanced triangleY triangleRates := by
  refine (isComplexBalanced_iff _ _).mpr ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
  intro i
  fin_cases i <;>
    norm_num [triangleRates, triangleY, Fin.sum_univ_three, monomial_eq_prod, Fin.prod_univ_one]

-- Around 0 → 1 → 2 → 0 the forward rate product is 8 and the reverse rate product is 1.
example : ¬ IsFormallyBalanced triangleRates := by
  intro h
  have hc := (isFormallyBalanced_iff _).mp h 0 id Function.injective_id (by
    intro i
    fin_cases i <;> norm_num [triangleRates])
  change (∏ i : Fin 3, triangleRates i (i + 1)) =
    ∏ i : Fin 3, triangleRates (i + 1) i at hc
  have h0 : (0 : Fin 3) + 1 = 1 := by decide
  have h1 : (1 : Fin 3) + 1 = 2 := by decide
  have h2 : (2 : Fin 3) + 1 = 0 := by decide
  norm_num [Fin.prod_univ_three, triangleRates, h0, h1, h2] at hc

-- The 0–1 pair has fluxes 2c and c at any positive concentration c.
example : ¬ IsDetailedBalanced triangleY triangleRates := by
  intro h
  obtain ⟨c, hc, hd⟩ := (isDetailedBalanced_iff _ _).mp h
  have he := hd 0 1
  norm_num [triangleRates, triangleY, monomial_eq_prod, Fin.prod_univ_one] at he
  linarith [hc 0]

end DomainsTest.Biology.Dynamics.ComplexDetailedBalance
