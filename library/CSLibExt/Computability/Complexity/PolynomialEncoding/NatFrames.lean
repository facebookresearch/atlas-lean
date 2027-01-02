/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.OfFn

/-!
# Natural-number tables in framed certificates

An entry is one self-delimiting binary payload. Lookups use the decoded index and return zero
if the table is malformed or the index is out of bounds.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt.BitstringEncoding Computability

/-- The natural number in frame `j` (zero-based), defaulting to zero on a failed lookup. -/
def rankAt (r : List Bool) (j : ℕ) := decodeNat (frameAt (encodeNat j) r)

/-- A raw frame lookup reads the rank at the decoded index, even for noncanonical indices. -/
theorem readRank (r j : List Bool) :
    decodeNat (frameAt j r) = rankAt r (decodeNat j) := by
  simp only [rankAt, frameAt, decode_encodeNat]

/-- Looking up an index in a table encoded from a finite function recovers its value. -/
theorem rank_ofFn {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    rankAt (bitEncode (List.ofFn r)) j = r j := by
  have hj : decodeNat (encodeNat j) < (List.ofFn r).length := by simp [decode_encodeNat]
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn r)) hj
  unfold rankAt
  exact (Option.some.inj h).trans (by simp [decode_encodeNat])

/-- Prepending or appending a frame to a decodable list of naturals adds the decoded payload
at the corresponding end. No canonical encoding of the payload or list is required. -/
theorem decode_nat_ends {w : List Bool} {l : List ℕ} (hw : bitDecode w = some l) (n : List Bool) :
    bitDecode (delimit n ++ w) = some (decodeNat n :: l) ∧
      bitDecode (w ++ delimit n) = some (l ++ [decodeNat n]) := by
  rw [decode_list_nat] at hw
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  have h (qs : List (List Bool)) : bitDecode (α := List ℕ) (qs.map delimit).flatten =
      some (qs.map decodeNat) := by rw [decode_list_nat, undelimitBlocks_flatten_delimit]; rfl
  rw [blocks_decode_sound hp]
  refine ⟨h (n :: ps), ?_⟩
  simpa only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil] using h (ps ++ [n])

end Cslib.Complexity.PolynomialEncoding.FrameLoop
