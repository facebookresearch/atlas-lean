/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to MINIMUM EDGE-COST FLOW

This test file checks:

1. `satDec_polyManyOneRed_minimumEdgeCostFlow` at its exact `Cslib.Complexity.PolyManyOneRed` type
   and under the `Cslib.CookLevin.PolyManyOneRed` alias.
2. Witness extraction (`exists_reduction`): a polynomial-time map sending accepted bit strings to
   accepted bit strings and rejected ones to rejected ones.
3. Transfer of NP-hardness (`minimumEdgeCostFlow_npHard`) from `satDec_npHard`.
4. Composition of `satDec_polyManyOneRed_minimumEdgeCostFlow` with `PolyManyOneRed.refl`.
5. Behavior on concrete inputs: the satisfiable empty CNF formula maps to a yes-instance, the
   unsatisfiable CNF formula `[[]]` maps to a no-instance, and the malformed bit string `[true]`
   maps to a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

-- 1. Exact statement type and historical alias.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumEdgeCostFlowDec :=
  satDec_polyManyOneRed_minimumEdgeCostFlow

example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec minimumEdgeCostFlowDec :=
  satDec_polyManyOneRed_minimumEdgeCostFlow

-- 2. Polynomial-time map preserving acceptance and rejection on every bit string.
theorem exists_reduction :
    ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      (∀ x, Cslib.CookLevin.satDec x = true → minimumEdgeCostFlowDec (f x) = true) ∧
      (∀ x, Cslib.CookLevin.satDec x = false → minimumEdgeCostFlowDec (f x) = false) := by
  obtain ⟨f, hf, hx⟩ := satDec_polyManyOneRed_minimumEdgeCostFlow
  exact ⟨f, hf, fun x h => (hx x).symm.trans h, fun x h => (hx x).symm.trans h⟩

-- 3. Transfer of NP-hardness from SAT.
theorem minimumEdgeCostFlow_npHard : Cslib.Complexity.NPHard minimumEdgeCostFlowDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minimumEdgeCostFlow

-- 4. Composition with the identity reduction.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minimumEdgeCostFlowDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_minimumEdgeCostFlow
    (Cslib.Complexity.PolyManyOneRed.refl _)

-- 5. Concrete inputs: empty CNF formula (yes), empty-clause CNF `[[]]` (no), and `[true]` (no).
example : ∃ f : List Bool → List Bool,
    minimumEdgeCostFlowDec (f (Cslib.CookLevin.encodeCNF [])) = true ∧
      minimumEdgeCostFlowDec (f (Cslib.CookLevin.encodeCNF [[]])) = false ∧
      minimumEdgeCostFlowDec (f [true]) = false := by
  obtain ⟨f, -, hx⟩ := satDec_polyManyOneRed_minimumEdgeCostFlow
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← hx]
    have hsat : Cslib.CookLevin.encodeCNF [] ∈ Cslib.CookLevin.SATLang :=
      ⟨[], rfl, fun _ => false, fun c hc => nomatch hc⟩
    simp [Cslib.CookLevin.satDec, hsat]
  · rw [← hx]
    have hunsat : Cslib.CookLevin.encodeCNF [[]] ∉ Cslib.CookLevin.SATLang := by
      rintro ⟨φ, hφ, σ, hσ⟩
      have hd := Cslib.CookLevin.decodeCNF_encodeCNF φ
      rw [hφ, Cslib.CookLevin.decodeCNF_encodeCNF] at hd
      obtain rfl := Option.some.inj hd
      obtain ⟨x, b, hl, -⟩ := hσ [] (by simp)
      cases hl
    simp [Cslib.CookLevin.satDec, hunsat]
  · rw [← hx]
    have hbad : [true] ∉ Cslib.CookLevin.SATLang := by
      rintro ⟨φ, hφ, -⟩
      have hd := Cslib.CookLevin.decodeCNF_encodeCNF φ
      rw [hφ] at hd
      have hnone : Cslib.CookLevin.decodeCNF [true] = none := by decide
      rw [hnone] at hd
      exact nomatch hd
    simp [Cslib.CookLevin.satDec, hbad]

end CSLibExtTest.Complexity.NPComplete.MinimumEdgeCostFlow
