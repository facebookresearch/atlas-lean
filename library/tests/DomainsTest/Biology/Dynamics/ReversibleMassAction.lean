/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReversibleMassAction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for reversible mass-action networks -/

namespace DomainsTest.Biology.Dynamics.ReversibleMassAction

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Dynamics.ReversibleMassAction

-- The single reversible reaction `X ⇌ Y`, with species `X = 0` and `Y = 1`.
private def isomerization : ReactionNetwork (Fin 2) (Fin 1) where
  src _ := ![1, 0]
  prod _ := ![0, 1]

-- The net rate is `kf x_X - kr x_Y`.
example (kf kr : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    netRate isomerization kf kr x 0 = kf 0 * x 0 - kr 0 * x 1 := by
  simp [netRate_apply, isomerization, Fin.prod_univ_two]

-- Powers are natural-number powers: at the zero state only `0 ^ 0 = 1` survives, so the net
-- rate of `X ⇌ Y` vanishes there for all rate constants.
example (kf kr : Fin 1 → ℝ) : netRate isomerization kf kr 0 = 0 := by
  funext j
  simp [netRate_apply, isomerization, Fin.prod_univ_two]

-- With `kf = 2` and `kr = 1` the positive state `(1, 2)` balances the reaction, so it is a
-- thermodynamic equilibrium (the hypotheses of the wanted statements can be met).
example : IsThermodynamicEquilibrium isomerization (fun _ => 2) (fun _ => 1) ![1, 2] := by
  refine (isThermodynamicEquilibrium_iff _ _ _ _).mpr ⟨fun s => by fin_cases s <;> norm_num, ?_⟩
  intro j
  fin_cases j
  norm_num [isomerization, Fin.prod_univ_two]

-- The positive state `(1, 1)` does not balance it.
example : ¬ IsThermodynamicEquilibrium isomerization (fun _ => 2) (fun _ => 1) ![1, 1] := by
  rw [isThermodynamicEquilibrium_iff]
  rintro ⟨-, h⟩
  have h0 := h 0
  norm_num [isomerization, Fin.prod_univ_two] at h0

-- Positivity is part of the definition: the zero state has zero net rate but is not a
-- thermodynamic equilibrium.
example : ¬ IsThermodynamicEquilibrium isomerization (fun _ => 1) (fun _ => 1) 0 := by
  rw [isThermodynamicEquilibrium_iff]
  rintro ⟨h, -⟩
  exact lt_irrefl _ (h 0)

-- The complex-stoichiometric matrix has each complex as its column.
example : complexMatrix isomerization 0 ⟨![1, 0], Or.inl ⟨0, rfl⟩⟩ = 1 := by
  simp [complexMatrix_apply]

example : complexMatrix isomerization 1 ⟨![1, 0], Or.inl ⟨0, rfl⟩⟩ = 0 := by
  simp [complexMatrix_apply]

-- The incidence matrix of the complex graph is `+1` at the product complex `Y` and `-1` at the
-- substrate complex `X`.
example : incidenceMatrix isomerization ⟨![0, 1], Or.inr ⟨0, rfl⟩⟩ 0 = 1 := by
  have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
  rw [incidenceMatrix_apply]
  simp [isomerization, Subtype.ext_iff, hne]

example : incidenceMatrix isomerization ⟨![1, 0], Or.inl ⟨0, rfl⟩⟩ 0 = -1 := by
  have hne : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
  rw [incidenceMatrix_apply]
  simp [isomerization, Subtype.ext_iff, hne]

-- A reaction whose substrate and product complexes coincide, `X ⇌ X`, has the zero column.
private def selfExchange : ReactionNetwork (Fin 1) (Fin 1) where
  src _ := ![1]
  prod _ := ![1]

example : incidenceMatrix selfExchange ⟨![1], Or.inl ⟨0, rfl⟩⟩ 0 = 0 := by
  rw [incidenceMatrix_apply]
  simp [selfExchange]

end DomainsTest.Biology.Dynamics.ReversibleMassAction
