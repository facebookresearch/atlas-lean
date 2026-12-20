/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Coding.ResidueQuotientDecoder
import Mathlib.Data.Fin.VecNotation

/-! # Noisy, rejected and boundary cases of bounded quotient decoding -/

namespace MathlibExtTest.Combinatorics.Coding.ResidueQuotientDecoder

open MathlibExt.Combinatorics.Coding.ResidueQuotientDecoder
open scoped Function

private def p : Fin 3 → ℕ := ![2, 3, 5]
private theorem cop : Pairwise (Nat.Coprime on p) := by
  change ∀ i j : Fin 3, i ≠ j → (p i).Coprime (p j)
  decide
private theorem pos : ∀ i, 0 < p i := by decide
private def received : Fin 3 → ℕ := ![1, 1, 4]

-- Message 4 was altered only modulo 2. The received residues pack to 19, and the bounded
-- pair (8,2) recovers 4 even though the received representative 19 itself is out of range.
example : pack p received cop = 19 ∧ Admissible 30 5 19 8 2 ∧ decode p received 5 cop = some 4 := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  exact (decode_eq_some_iff p received pos cop).mpr (by decide +kernel)

-- At K=N with no disagreement, z=1 saturates the allowed denominator bound.
example : decode p (fun _ ↦ 29) 30 cop = some 29 ∧ Admissible 30 30 29 29 1 := by
  exact ⟨(decode_eq_some_iff p _ pos cop).mpr (by decide +kernel), by decide⟩

-- The numerator inequality really must be strict. At r=m=0, y=N and z=1 satisfy the
-- congruence and both weak squared inequalities, but the quotient would be N rather than 0.
example : 30 ≡ 0 * 1 [MOD 30] ∧ 30 ^ 2 = 30 * 30 ∧ ¬ Admissible 30 30 0 30 1 := by decide

-- For K=2, neither message 0 nor message 1 fits the received residues within budget.
example : decode p (fun _ ↦ 2) 2 cop = none := by decide +kernel

end MathlibExtTest.Combinatorics.Coding.ResidueQuotientDecoder
