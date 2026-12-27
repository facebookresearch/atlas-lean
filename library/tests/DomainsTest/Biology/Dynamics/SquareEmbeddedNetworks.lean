/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.SquareEmbeddedNetworks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for orientations of square embedded networks

A two-square can have negative orientation even when every one-square has nonnegative
orientation. The empty selection has positive orientation.
-/

namespace DomainsTest.Biology.Dynamics.SquareEmbeddedNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Dynamics.SquareEmbeddedNetworks

/-- The two reactions have source rows $(1,0),(0,1)$ and product rows $(0,2),(2,0)$. -/
private def pair : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![1, 0], ![0, 1]]
  prod := ![![0, 2], ![2, 0]]

example : IsSquareEmbedding pair id id := by
  refine ⟨Function.injective_id, Function.injective_id, ?_, ?_⟩
  · rintro a ⟨i, ⟨h, _⟩ | ⟨_, h⟩⟩
    · have := congrFun h a
      fin_cases a <;> simp [pair] at this
    · have := congrFun h (1 - a)
      fin_cases a <;> norm_num [pair] at this
  · intro b
    exact ⟨b, Or.inl (by fin_cases b <;> decide)⟩

example : ∀ (s r : Fin 1 → Fin 2), IsSquareEmbedding pair s r →
    0 ≤ orientation (squareRestriction pair s r) := by
  rw [orientation_one_nonneg_iff]
  rintro a ⟨i, hi, hlt⟩
  fin_cases a <;> fin_cases i <;> simp [pair] at hi hlt

example : orientation pair = -1 := by
  apply Real.sign_of_neg
  norm_num [Matrix.det_fin_two, reactantMatrix, reactionMatrix, pair]

example : orientation (squareRestriction pair (Fin.elim0) (Fin.elim0)) = 1 := by
  simp [orientation]

example : orientation (squareRestriction pair (fun _ : Fin 1 => 1) (fun _ => 0)) = 0 := by
  apply orientation_eq_zero_of_nonreactant _ _ _ 0
  intro a
  rfl

end DomainsTest.Biology.Dynamics.SquareEmbeddedNetworks
