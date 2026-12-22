/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FiniteFieldSubsetSumMemNP

/-!
# FINITE-FIELD SUBSET SUM NP membership tests

The tests decide the rows `10` and `11` with the target `01`, which both rows reach with the bound
`2` and no single row reaches with the bound `1`, and an instance with no rows and the target `0`.
They also extract the verifier that NP membership provides, as the CONJUNCTIVE BOOLEAN QUERY
membership tests do.
-/

namespace CSLibExtTest.Complexity.NPComplete.FiniteFieldSubsetSumMemNP

open Matrix
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
  (DecodingOfLinearCodesInstance coeffMatrix target)

-- The rows `10` and `11`, the target `01` and the bound `K`.
private abbrev pair (K : ℕ) : DecodingOfLinearCodesInstance :=
  ([[true, false], [true, true]], [false, true], K)

-- The two rows sum to `01`.
private theorem pair_two_accepted : finiteFieldSubsetSumDec (bitEncode (pair 2)) = true := by
  classical
  have hw : WellFormed (pair 2) := by
    unfold WellFormed MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes.WellFormed
    decide
  simp only [finiteFieldSubsetSumDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨hw, fun _ => 1, by decide, by decide⟩

-- No single row is `01`.
private theorem pair_one_rejected : finiteFieldSubsetSumDec (bitEncode (pair 1)) = false := by
  classical
  have key : ∀ x : Fin 2 → ZMod 2, hammingNorm x ≤ 1 →
      x ᵥ* coeffMatrix (pair 1) ≠ target (pair 1) := by
    decide
  simp only [finiteFieldSubsetSumDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, x, hx, he⟩
  exact key x hx he

-- With no rows, the empty sum is the target `0`.
example : finiteFieldSubsetSumDec
    (bitEncode (([], [false], 1) : DecodingOfLinearCodesInstance)) = true := by
  classical
  simp only [finiteFieldSubsetSumDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ => 0, by decide, by decide⟩
  unfold WellFormed MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes.WellFormed
  decide

-- The verifier accepts a short certificate of `pair 2` and none of `pair 1`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (pair 2)).length ∧
      R (bitEncode (pair 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (pair 1)).length →
      R (bitEncode (pair 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := finiteFieldSubsetSum_mem_NP
  refine ⟨p, R, hR, (h _).mp pair_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (pair 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [pair_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.FiniteFieldSubsetSumMemNP
