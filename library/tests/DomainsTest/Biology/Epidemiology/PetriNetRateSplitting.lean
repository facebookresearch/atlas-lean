/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PetriNetRateSplitting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the splitting of Petri net disease rate equations -/

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Epidemiology

-- The SIR model: compartments `S, I, R`, infection `S + I → 2 I` and recovery `I → R`.
private def sir : Cslib.PlaceTransitionNet (Fin 3) (Fin 2) where
  nonempty := ⟨.inl 0⟩
  input := ![![1, 0], ![1, 1], ![0, 0]]
  output := ![![0, 2, 0], ![0, 0, 1]]

example (β γ : ℝ) (x : Fin 3 → ℝ) :
    (ReactionNetwork.mk (fun j p => sir.input p j) sir.output).massActionField ![β, γ] x 1 =
      β * (x 0 * x 1) - γ * x 1 := by
  rw [petriNet_diseaseRate_eq_sub sir ![β, γ] {1} ∅ {0} {1} (by decide) (by decide) (by decide) x
    (Finset.mem_singleton_self 1)]
  norm_num [sir, Fin.prod_univ_succ]

-- Without the covering condition the formula fails: a transition that only creates infected
-- individuals has no input from the disease compartment, so it is in no module.
private def importation : Cslib.PlaceTransitionNet (Fin 1) (Fin 1) where
  nonempty := ⟨.inl 0⟩
  input _ _ := 0
  output _ _ := 1

example : (∀ j, j ∈ (∅ : Finset (Fin 1)) ↔
      j ∉ (∅ : Finset (Fin 1)) ∧ j ∉ (∅ : Finset (Fin 1)) ∧
        ∃ p ∈ ({0} : Finset (Fin 1)), importation.input p j ≠ 0) ∧
    (ReactionNetwork.mk (fun j p => importation.input p j) importation.output).massActionField
      1 0 0 = 1 :=
  ⟨by decide, by simp [ReactionNetwork.massActionField, importation]⟩
