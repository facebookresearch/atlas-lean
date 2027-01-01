/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction from SAT to `PMPM|outtree; pᵢ = 1|L_max` -/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

/-- One polynomial-time map sends `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁)`, whose only model sets
both variables to true, to a yes-instance. It sends the same formula with the further clause
`¬x₀ ∨ ¬x₁`, which is unsatisfiable although no clause is empty, and a bit string that encodes no
formula to no-instances. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multipurposeParallelOutTreeMaxLatenessDec (f (encodeCNF
      [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)]])) = true ∧
    multipurposeParallelOutTreeMaxLatenessDec (f (encodeCNF
      [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
        [(0, false), (1, false)]])) = false ∧
    multipurposeParallelOutTreeMaxLatenessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeParallelOutTreeMaxLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    cases h₀ : v 0 <;> cases h₁ : v 1 <;> simp [exists_or, h₀, h₁] at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

/-- With the certificate of polynomial size, the reduction makes the scheduling problem
NP-complete. -/
example : Cslib.Complexity.NPComplete multipurposeParallelOutTreeMaxLatenessDec :=
  ⟨multipurposeParallelOutTreeMaxLateness_mem_NP, fun L hL =>
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans
      satDec_polyManyOneRed_multipurposeParallelOutTreeMaxLateness⟩

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
