/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedRelation
import MathlibExt.Computability.TuringMachine.Composition

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.DecodedRelation

-- A missing entry uses the nonzero fallback, not the last value or an empty payload.
example : ∃ p : List Bool → Bool, IsPolyTime p ∧
    p (bitEncode (([2], 1) : List ℕ × ℕ)) = true ∧
    p (bitEncode (([2], 0) : List ℕ × ℕ)) = false := by
  let R := fun s (x : List ℕ × ℕ) => bitDecode s = some x
  have h : Reads R id := ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ hs => hs⟩
  have entry := h.fst.getD h.snd 7
  obtain ⟨p, hp, he⟩ := (entry.eq (Reads.const 7)).and (h.snd.lt entry)
  have e (j : ℕ) := he _ ([2], j) (bitDecode_bitEncode _)
  refine ⟨p, hp, (e 1).mpr (by decide), ?_⟩
  rw [← Bool.not_eq_true, e 0]
  decide
