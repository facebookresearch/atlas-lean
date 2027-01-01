/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsDefs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage

/-!
# SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST with costs in {-1, 0, 1} belongs to NP

The decision problem `sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec` belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SequencingToMinimizeMaximumCumulativeCost
  (SequencingToMinimizeMaximumCumulativeCostInstance cost
    sequencingToMinimizeMaximumCumulativeCostDec sequencingToMinimizeMaximumCumulativeCost_mem_NP)

private abbrev Bits := List Bool

/-- The encoded cost pair `e = (p, q)` has `p < q + 2` and `q < p + 2`. -/
private def ternaryPair (_ e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) <
      decodeNat (encodeNat (decodeNat (afterFrame e) + decodeNat (encodeNat 2)))) &&
    decide (decodeNat (afterFrame e) <
      decodeNat (encodeNat (decodeNat (firstFrame e) + decodeNat (encodeNat 2))))

/-- `x` decodes to an instance whose costs are all `-1`, `0` or `1`. -/
private def accept (x : Bits) : Bool :=
  (bitDecode (α := SequencingToMinimizeMaximumCumulativeCostInstance) x).isSome &&
    allF ternaryPair [] (firstFrame x)

/-- Keep `x` when it decodes to an instance whose costs are all `-1`, `0` or `1`; otherwise send
it to `[]`. -/
private def restrict (x : Bits) : Bits := if accept x then x else []

private theorem poly_restrict : IsPolyTime restrict := by
  have hid : IsPolyTime fun x : Bits => x := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h2 := polyConst (encodeNat 2)
  have hpair := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hd := polyDecodable_prod hpair (polyDecodable_prod hpair
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ hid
  have hP : IsPolyTime fun s => ternaryPair (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) (polyEncodeAdd (hA.comp hA) h2))
      (polyNatLt (hA.comp hA) (polyEncodeAdd (hA.comp hF) h2))
  exact polyIte (combine Bool.and hd (polyAllF hP (polyConst []) hF)) hid (polyConst [])

private theorem accept_eq {x : Bits} {i : SequencingToMinimizeMaximumCumulativeCostInstance}
    (hx : bitDecode x = some i) :
    accept x = i.1.all fun c => decide (c.1 < c.2 + 2) && decide (c.2 < c.1 + 2) := by
  obtain ⟨costs, rest⟩ := i
  simp only [accept, hx, Option.isSome_some, Bool.true_and]
  refine allF_decode (decode_pair_fields hx).1 fun e c he => ?_
  obtain ⟨p, q⟩ := c
  obtain ⟨hp, hq⟩ := decode_pair_fields he
  simp only [ternaryPair, decode_encodeNat]
  rw [Option.some.inj hp, Option.some.inj hq]

private theorem accept_iff {x : Bits} {i : SequencingToMinimizeMaximumCumulativeCostInstance}
    (hx : bitDecode x = some i) :
    accept x = true ↔ ∀ t, cost i t = -1 ∨ cost i t = 0 ∨ cost i t = 1 := by
  rw [accept_eq hx, List.all_eq_true]
  constructor
  · intro h t
    have := h (i.1.get t) (List.get_mem _ _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [cost]
    omega
  · intro h c hc
    obtain ⟨t, rfl⟩ := List.get_of_mem hc
    have := h t
    simp only [cost] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem restrict_correct (x : Bits) :
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec x =
      sequencingToMinimizeMaximumCumulativeCostDec (restrict x) := by
  classical
  have hnil : sequencingToMinimizeMaximumCumulativeCostDec [] = false := rfl
  cases hx : bitDecode (α := SequencingToMinimizeMaximumCumulativeCostInstance) x with
  | none =>
    unfold restrict
    split_ifs
    · simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec,
        sequencingToMinimizeMaximumCumulativeCostDec, hx]
    · simp [sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, hx, hnil]
  | some i =>
    unfold restrict
    by_cases h : accept x = true
    · simp only [h, ↓reduceIte, sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec,
        sequencingToMinimizeMaximumCumulativeCostDec, hx, WellFormed]
      exact decide_eq_decide.mpr
        ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, (accept_iff hx).mp h⟩, h'.2⟩⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hnil,
        sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec, hx]
      exact decide_eq_false fun h' => h ((accept_iff hx).mpr h'.1.2)

/-- **SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST belongs to NP with costs in `{-1, 0, 1}`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeMaximumCumulativeCostTernaryCosts_mem_NP :
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec ∈ Cslib.Complexity.NP := by
  -- With every cost in `{-1, 0, 1}` the problem is the unrestricted one; the filter sends every
  -- other bit string to `[]`, which that problem rejects. NP is closed under such maps.
  have h : sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec =
      sequencingToMinimizeMaximumCumulativeCostDec ∘ restrict :=
    funext restrict_correct
  rw [h]
  exact comp_mem_NP sequencingToMinimizeMaximumCumulativeCost_mem_NP poly_restrict

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts
