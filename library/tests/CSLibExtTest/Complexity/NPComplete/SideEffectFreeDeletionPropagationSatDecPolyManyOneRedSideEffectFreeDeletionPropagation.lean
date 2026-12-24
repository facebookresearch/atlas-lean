/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationSatDecPolyManyOneRedSideEffectFreeDeletionPropagation

/-!
# Tests for side-effect-free deletion propagation

The same polynomial-time map distinguishes a satisfiable pair of clauses, contradictory
units, and an incomplete encoding.
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

private theorem on_formula (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  change IsSATEncoded (encodeCNF φ) ↔ _
  exact ⟨fun ⟨_, he, hs⟩ => encodeCNF_injective he ▸ hs, fun hs => ⟨_, rfl, hs⟩⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    sideEffectFreeDeletionPropagationDec
      (f (encodeCNF [[(7, true), (9, false)], [(7, false)]])) = true ∧
    sideEffectFreeDeletionPropagationDec (f (encodeCNF [[(7, true)], [(7, false)]])) = false ∧
    sideEffectFreeDeletionPropagationDec (f []) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_sideEffectFreeDeletionPropagation
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← he, on_formula]
    refine ⟨fun _ => false, ?_⟩
    simp
  · rw [← he, Bool.eq_false_iff, ne_eq, on_formula]
    rintro ⟨v, hv⟩
    have ht := hv [(7, true)] (by simp)
    have hf := hv [(7, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    grind
  · rw [← he]
    have hn : [] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      contradiction
    simp [satDec, hn]
