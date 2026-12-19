/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExternalMacroDataCompressionExternalMacroDataCompressionMemNP
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# External macro data compression with fixed pointer cost belongs to NP

For a fixed pointer cost `h`, an instance `(k, s, B)` is decided as the [SR22] instance
`(k, s, h, B)` (`withCost h`). The map sending the encoding of `(k, s, B)` to the encoding of
`(k, s, h, B)`, and every undecodable bit string to the encoding of a malformed [SR22] instance, is
polynomial-time and preserves the decision on every bit string. So membership in NP follows from
`ExternalMacroDataCompression.externalMacroDataCompression_mem_NP` through
`MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed`.

The definitions of the fixed-cost problem are those of
`WantedExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCostWanted`, moved here
unchanged so that the proof can use them; that module keeps the problem description and its
citations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost

@[expose] public section

/-- An instance: the alphabet size `k` (`Σ = {0, …, k - 1}`), the string `s`, and the bound
`B`; the pointer cost `h` is fixed. -/
abbrev ExternalMacroDataCompressionFixedPointerCostInstance := ℕ × List ℕ × ℕ

/-- The [SR22] instance `(k, s, h, B)` of an instance `(k, s, B)` and the fixed pointer cost
`h`. -/
abbrev withCost (h : ℕ) (i : ExternalMacroDataCompressionFixedPointerCostInstance) :
    ExternalMacroDataCompression.ExternalMacroDataCompressionInstance :=
  (i.1, i.2.1, h, i.2.2)

open Classical in
/-- EXTERNAL MACRO DATA COMPRESSION for a fixed pointer cost `h` as a decision problem over
bitstrings. -/
noncomputable def externalMacroDataCompressionFixedPointerCostDec (h : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ExternalMacroDataCompressionFixedPointerCostInstance) x with
  | some i => decide (ExternalMacroDataCompression.WellFormed (withCost h i) ∧
      ExternalMacroDataCompression.ExternalMacroDataCompressionFeasible (withCost h i))
  | none => false

end

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- The [SR22] instance that undecodable bit strings are sent to; its bound `0` makes it
malformed. -/
private def reject : ExternalMacroDataCompression.ExternalMacroDataCompressionInstance :=
  (0, [], 0, 0)

/-- The reduction to [SR22]: decode `(k, s, B)` and encode `(k, s, h, B)`. -/
private def reduce (h : ℕ) (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ExternalMacroDataCompressionFixedPointerCostInstance) x).elim
    reject (withCost h))

private theorem rawWithCost (h : ℕ) : PolyRaw (withCost h) := by
  have h₁ : PolyRaw (fun i : ExternalMacroDataCompressionFixedPointerCostInstance => i.1) :=
    PolyRaw.fst
  have h₂ : PolyRaw (fun i : ExternalMacroDataCompressionFixedPointerCostInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have h₃ : PolyRaw (fun i : ExternalMacroDataCompressionFixedPointerCostInstance => i.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  exact h₁.pair (h₂.pair ((PolyRaw.const h).pair h₃))

private theorem poly_reduce (h : ℕ) : IsPolyTime (reduce h) := by
  have hc : PolyCanonical ExternalMacroDataCompressionFixedPointerCostInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
  have hd : PolyDecodable ExternalMacroDataCompressionFixedPointerCostInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd (rawWithCost h) reject).comp polyEncode

private theorem reduce_correct (h : ℕ) (x : List Bool) :
    externalMacroDataCompressionFixedPointerCostDec h x =
      ExternalMacroDataCompression.externalMacroDataCompressionDec (reduce h x) := by
  unfold externalMacroDataCompressionFixedPointerCostDec reduce
  cases hx : bitDecode (α := ExternalMacroDataCompressionFixedPointerCostInstance) x with
  | none =>
    simp [ExternalMacroDataCompression.externalMacroDataCompressionDec, bitDecode_bitEncode,
      reject, ExternalMacroDataCompression.WellFormed]
  | some i =>
    simp [ExternalMacroDataCompression.externalMacroDataCompressionDec, bitDecode_bitEncode]

/-- **EXTERNAL MACRO DATA COMPRESSION belongs to NP for every fixed pointer cost `h ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem externalMacroDataCompressionFixedPointerCost_mem_NP (h : ℕ) (hh : 2 ≤ h) :
    externalMacroDataCompressionFixedPointerCostDec h ∈ Cslib.Complexity.NP := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hh
  exact MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed
    ExternalMacroDataCompression.externalMacroDataCompression_mem_NP
    ⟨reduce (2 + n), poly_reduce (2 + n), reduce_correct (2 + n)⟩

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompressionFixedPointerCost
