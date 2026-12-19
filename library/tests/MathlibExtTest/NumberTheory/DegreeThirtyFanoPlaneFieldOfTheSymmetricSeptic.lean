/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DegreeThirtyFanoPlaneFieldOfTheSymmetricSeptic

import Mathlib.Tactic

open MetaMathlibExt Polynomial

example :
    let f : ℚ[X] := X ^ 7 - X - 1
    ∃ K : IntermediateField ℚ f.SplittingField,
      Module.finrank ℚ K = 30 ∧ Nat.card K.fixingSubgroup = 168 ∧
      IntermediateField.normalClosure ℚ K f.SplittingField = ⊤ := by
  intro f
  obtain ⟨e, d, h⟩ := degree_thirty_fano_plane_field_symmetric_septic
  obtain ⟨_, _, _, _, degree, card, _, _, normal, _⟩ := h
  exact ⟨_, degree, card, normal⟩

example :
    ∃ q : Fin 3 → (ZMod 3)[X], Function.Injective q ∧
      ∀ j, Irreducible (q j) ∧ (q j).natDegree = 10 := by
  obtain ⟨q, inj, degrees, _⟩ := prime_reductions_fano_plane_polynomial.2.2
  exact ⟨q, inj, fun j ↦ ⟨(degrees j).2.1, by fin_cases j <;> exact (degrees _).2.2⟩⟩
