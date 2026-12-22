/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NQueensCompletionMemNP

/-!
# Boundary cases for N-QUEENS COMPLETION
-/

namespace CSLibExtTest.Complexity.NPComplete.NQueensCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

-- Column zero has an empty unary payload. Even the empty one-cell board has a certificate.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w, w.length ≤ p.eval (bitEncode [[false]]).length ∧ R (bitEncode [[false]], w) = true := by
  obtain ⟨p, R, hR, h⟩ := nQueensCompletion_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  classical
  simp only [nQueensCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, {(0, 0)}, ?_, rfl, ?_, ?_⟩
  · refine ⟨by decide, by simp [size], ?_, ?_⟩ <;>
      unfold size <;> simp only [List.length_cons, List.length_nil] <;> intros <;> omega
  · simp [size]
  · simp [Attacks]
  · unfold Placed size
    decide

-- A diagonal conflict is a no-instance even though the queens use disjoint rows and columns.
example : nQueensCompletionDec (bitEncode [[true, false], [false, true]]) = false := by
  classical
  simp only [nQueensCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, S, _, _, safe, placed⟩
  exact safe _ (placed 0 (by decide) 0 (by decide) rfl) _
    (placed 1 (by decide) 1 (by decide) rfl) (by unfold Attacks; decide)

example : nQueensCompletionDec (bitEncode ([[]] : List (List Bool))) = false := by
  classical
  simp [nQueensCompletionDec, WellFormed, size]

example : nQueensCompletionDec [true] = false := by
  have hx : bitDecode (α := NQueensCompletionInstance) [true] = none := rfl
  simp [nQueensCompletionDec, hx]

end CSLibExtTest.Complexity.NPComplete.NQueensCompletionMemNP
