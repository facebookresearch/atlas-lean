/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChocoBananaHardness

/-!
# Tests of the reduction to CHOCO BANANA

Opposite unit clauses can both hold exactly when they name different variables.
The same reduction must reject the empty bit string, which encodes no formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChocoBananaHardness

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.ChocoBanana

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    chocoBananaDec (f []) = false ∧ ∀ x y : ℕ,
      chocoBananaDec (f (encodeCNF [[(x, true)], [(y, false)]])) = decide (x ≠ y) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chocoBanana
  refine ⟨f, hf, ?_, ?_⟩
  · have hn : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hl := encodeCNF_length φ
      rw [he, List.length_nil] at hl
      omega
    rw [← h, satDec, ite_eq_right hn]
  · intro x y
    have hs : encodeCNF [[(x, true)], [(y, false)]] ∈ SATLang ↔ x ≠ y := by
      constructor
      · rintro ⟨φ, he, v, hv⟩ rfl
        obtain rfl := encodeCNF_injective he
        have ht := hv [(x, true)] (by simp)
        have hf' := hv [(x, false)] (by simp)
        simp at ht hf'
        exact Bool.false_ne_true (hf'.symm.trans ht)
      · intro hxy
        refine ⟨_, rfl, fun i => decide (x = i), ?_⟩
        simp [hxy]
    rw [← h, satDec]
    simp [hs]

end CSLibExtTest.Complexity.NPComplete.ChocoBananaHardness
