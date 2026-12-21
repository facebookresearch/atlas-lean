/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.LinearErasureChannelRate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Ternary erasure masks: exact enumeration and iid error probability -/

namespace Cslib.CodingTheory.LinearErasureChannelRateTest

open LinearErasureChannelRate LinearCode Matrix Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

private abbrev F := ZMod 3
private def H : Matrix (Fin 1) (Fin 2) F := !![1, 2]

-- The kernel is the ternary repetition code. One visible symbol suffices, whereas two
-- erasures give multiple completions. Two unequal visible symbols give no completion.
example : decode H ![none, some 2] = some ![2, 2] ∧ decode H ![none, none] = none ∧
    decode H ![some 1, some 2] = none := by decide +kernel

-- For one erased position, precisely three of nine one-row matrices kill a nonzero difference
-- there; the union bound gives 2/3. Erasing neither or both positions gives the endpoints.
example : (ambiguous F 1 ({0} : Finset (Fin 2))).card = 3 ∧
    (ambiguous F 1 (∅ : Finset (Fin 2))).card = 0 ∧
    (ambiguous F 1 (univ : Finset (Fin 2))).card = 9 := by decide +kernel

-- Under independent erasures of probability p, the maximal message error is exactly p²,
-- for the very same matrix. This includes the noiseless and fully erased endpoints.
example (p : unitInterval) (c : Fin 2 → F) (hc : c ∈ ofParityCheck H) :
    (randomSubsetLaw fun _ : Fin 2 ↦ p).real {b | decode H (receive b c) ≠ some c} =
      (p : ℝ) ^ 2 := by
  have cases' : ∀ x : Fin 2 → F, syndrome H x = 0 → ∀ b : Fin 2 → Bool,
      (decode H (receive b x) ≠ some x ↔ ∀ i, b i = true) := by decide +kernel
  have hs : {b | decode H (receive b c) ≠ some c} = containsEvent (univ : Finset (Fin 2)) := by
    ext b; simpa [containsEvent] using cases' c (mem_ofParityCheck.mp hc) b
  rw [hs, randomSubsetLaw_real_containsEvent]; simp

end Cslib.CodingTheory.LinearErasureChannelRateTest
