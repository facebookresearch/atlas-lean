/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegrityPreservingCut

/-!
# Decision preservation for 3SAT inputs

One polynomial-time map must accept a satisfiable formula and reject contradictory units,
a satisfiable four-literal clause and a malformed encoding.
-/

open Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

example : ∃ g : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime g ∧
    integrityPreservingCutDec (g (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    integrityPreservingCutDec (g (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    integrityPreservingCutDec
      (g (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]])) = false ∧
    integrityPreservingCutDec (g []) = false := by
  classical
  obtain ⟨g, hg, h⟩ := sat3Dec_polyManyOneRed_integrityPreservingCut
  refine ⟨g, hg, ?_⟩
  rw [← h, ← h, ← h, ← h]
  simp only [sat3Dec, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨_, rfl, by decide, fun _ => true, ?_⟩, ?_, ?_, ?_⟩
  · simp
  · rintro ⟨φ, he, _, v, hv⟩
    have := encodeCNF_injective he
    subst φ
    simp at hv
  · rintro ⟨φ, he, h3, _⟩
    have := encodeCNF_injective he
    subst φ
    simp [is3] at h3
  · rintro ⟨φ, he, _⟩
    have := congrArg List.length he
    rw [encodeCNF_length, List.length_nil] at this
    omega
