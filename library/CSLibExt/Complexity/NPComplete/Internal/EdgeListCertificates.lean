/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Helpers for certificates over edge lists

Internal helpers shared by membership proofs whose instances are graphs given by a vertex count
and an edge list, and whose verifiers read binary numerals:

* the alias `Row` of a pair of numbers with a number, the relation `edge` of an edge list in
  either direction, the simplicity condition `Simple` on an edge list and its consequence
  `edge_lt`;
* the equality test `eqN` of decoded binary numerals, the decoding facts `of_decode` and
  `pair_eq`, and the length bound `bits_le` of a binary numeral.

They repeat private helpers of
`CSLibExt.Complexity.NPComplete.TreewidthHamiltonianMemNP` (`edge`, `edge_lt`, `of_decode`,
`bits_le`), `CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteMemNP` (`Simple`, `eqN`),
`CSLibExt.Complexity.NPComplete.AchromaticNumberTreesMemNP` and
`CSLibExt.Complexity.NPComplete.DominatingSetComparabilityMemNP` (`eqN`),
`CSLibExt.Complexity.NPComplete.BOneCPGRecognitionBOneCPGRecognitionMemNP` (`pointValue_fields`,
here `pair_eq`) and
`CSLibExt.Complexity.NPComplete.DeadlockExposurePacketSwitchingDeadlockExposurePacketSwitchingMemNP`
(`PacketCount`, here `Row`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Internal.EdgeListCertificates

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat)

-- A pair of numbers with a number, such as an edge with a color.
abbrev Row := (ℕ × ℕ) × ℕ

-- The edge list `es` lists the pair `(u, v)` in one of its two directions.
def edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- The edge list `es` describes a simple graph on `n` vertices: no repeated entry, both ends below
-- `n`, no loop and no reversed copy.
abbrev Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

-- The ends of a listed edge of a simple edge list are distinct vertices.
theorem edge_lt {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es) {u v : ℕ}
    (h : edge es u v) : u < n ∧ v < n ∧ u ≠ v := by
  rcases h with h | h
  · exact ⟨(hs.2 _ h).1, (hs.2 _ h).2.1, (hs.2 _ h).2.2.1⟩
  · exact ⟨(hs.2 _ h).2.1, (hs.2 _ h).1, fun e => (hs.2 _ h).2.2.1 e.symm⟩

-- Equality of the numbers two bit strings decode to, canonical or not.
def eqN (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

-- A bit string that decodes to the number `a` has binary value `a`.
theorem of_decode {b : List Bool} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

-- A bit string that decodes to a pair of numbers holds them in its first frame and after it.
theorem pair_eq {e : List Bool} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    (decodeNat (firstFrame e), decodeNat (afterFrame e)) = p :=
  Prod.ext (of_decode (decode_pair_fields h).1) (of_decode (decode_pair_fields h).2)

-- A number has at most as many bits as its value.
theorem bits_le (a : ℕ) : (bitEncode a).length ≤ a := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

end MetaMathlibExt.Complexity.NPComplete.Internal.EdgeListCertificates
