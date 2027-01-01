/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsPartition
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to undirected flow with real values and integer lower bounds

There is a polynomial-time many-one reduction from SAT to undirected flow with lower bounds
when real flow values are allowed. It preserves the decision on every bit string, including
malformed inputs. This is the reduction from SAT, not a proof of strong NP-hardness.
The other requirement for NP-completeness, membership in NP, is proved separately as
`undirectedFlowWithLowerBoundsNonIntegral_mem_NP`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (1979, p. 216, ND37, comment)][garey1979computers] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

open BitstringEncoding ComplexityTheory Partition Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open FrameLoop FrameMap StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ × ℕ × ℕ

-- Copy the payload bits of each frame but write a terminator only for a nonempty frame.
private def skipZero :=
  blocks [] (fun b => [true, b]) (fun last => if last.isSome then [false] else [])

private theorem skipZero_frames (ps : List Bits) :
    skipZero (ps.map delimit).flatten = ((ps.filter (· != [])).map delimit).flatten := by
  induction ps with
  | nil => exact blocks_nil ..
  | cons p ps ih =>
    unfold skipZero at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih]
    by_cases h : p = []
    · subst p
      rfl
    · have hlast : p.getLast?.isSome = true := by simp [h]
      rw [hlast, List.filter_cons_of_pos (by simp [h]), List.map_cons, List.flatten_cons,
        List.nil_append, delimit_eq]
      rfl

private def recordBits (a : ℕ) (i x : Bits) : Bits :=
  let p := normalizeNat (frameAt (encodeNat i.length) x)
  delimit (delimit (encodeNat a) ++ (delimit (encodeNat (i.length + 3)) ++ (delimit p ++ p)))

private def side (a : ℕ) (x : Bits) : Bits :=
  (List.range (frameMarks x).length).flatMap fun j => recordBits a (List.replicate j false) x

private def emit (x : Bits) : Bits :=
  delimit (encodeNat ((frameMarks x).length + 3)) ++
    (delimit (delimit (bitEncode ((1, 2, 1, 1) : Edge)) ++ (side 0 x ++ side 1 x)) ++
      bitEncode ((1, 2, 1) : ℕ × ℕ × ℕ))

private theorem emit_frames (ps : List Bits) :
    emit (ps.map delimit).flatten = bitEncode (partitionNetwork (ps.map decodeNat)) := by
  have row (a : ℕ) : side a (ps.map delimit).flatten =
      bitEncode ((List.range ps.length).map fun j =>
        (a, j + 3, (ps.map decodeNat).getD j 0, (ps.map decodeNat).getD j 0)) := by
    rw [side, frameMarks_frames, List.length_replicate, bitEncode_eq_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro j hj
    have nat : (ps.map decodeNat).getD j 0 = decodeNat (ps.getD j []) :=
      List.getD_map ps [] decodeNat
    simp only [recordBits, List.length_replicate, frameAt,
      undelimitBlocks_flatten_delimit, decode_encodeNat, normalizeNat_eq_encode_decode, nat]
    rfl
  have append (l r : List Edge) : bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  rw [emit, partitionNetwork_eq]
  simp only [frameMarks_frames, List.length_replicate, List.length_map, row]
  change _ = delimit (encodeNat (ps.length + 3)) ++ (delimit (bitEncode (_ :: _)) ++ _)
  rw [bitEncode_cons, append]

private def convertList (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then emit (skipZero x) else []

private theorem convert_correct (x : Bits) :
    partitionDec x = nonIntegralDec (convertList x) := by
  classical
  rw [partitionDec, decode_list_nat, convertList]
  cases hx : undelimitBlocks x with
  | none => rfl
  | some ps =>
    simp only [Option.map_some, Option.isSome_some, ite_true]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, blocks_decode_sound hx, skipZero_frames, emit_frames]
    have drop : (ps.filter (· != [])).map decodeNat = (ps.map decodeNat).filter (· != 0) := by
      rw [List.filter_map]
      have eq : ((· != 0) ∘ decodeNat) = (fun p : Bits => p != []) := by
        funext p
        rw [Bool.eq_iff_iff]
        simp [decodeNat_eq_zero_iff]
      rw [eq]
    have pos : ∀ n ∈ (ps.map decodeNat).filter (· != 0), 0 < n := by
      intro n hn
      exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hn).2)
    rw [drop, nonIntegralDec_partitionNetwork pos]
    unfold PartitionFeasible
    rw [List.sum_filter_bne_zero]
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s.filter (· != 0), hs.filter _, by rwa [List.sum_filter_bne_zero]⟩
    · rintro ⟨s, hs, he⟩
      exact ⟨s, hs.trans List.filter_sublist, he⟩

-- The vertex count and item labels both use the same offset from a unary index.
private theorem polyOffset {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => delimit (encodeNat ((f s).length + 3))) := by
  simpa only [Function.comp_def, List.length_append, List.length_cons, List.length_nil]
    using (polyAppend hf (polyConst [false, false, false])).comp
      CardinalitySubsetSum.polyFramedLength

private theorem polyRecord (a : ℕ) :
    IsPolyTime fun s => recordBits a (firstFrame s) (afterFrame s) := by
  have hi : IsPolyTime (fun s => encodeNat (firstFrame s).length) := by
    have h := polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
    simpa only [Function.comp_def, firstFrame_delimit] using
      (polyAppend h (polyConst [])).comp polyFirstFrame
  have hp := (polyFrameAt hi polyAfterFrame).comp NormalizeMachine.isPolyTime_normalizeNat
  exact (polyPack (polyConst (encodeNat a))
    (polyAppend (polyOffset polyFirstFrame) (polyPack hp hp))).comp polyDelimit

private theorem polyConvert : IsPolyTime convertList := by
  have hm : IsPolyTime frameMarks := polyScan marksStep (fun _ => []) false
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hs (a : ℕ) : IsPolyTime (side a) :=
    polyTabulate hm hid (f := recordBits a) (polyRecord a)
  have he : IsPolyTime emit := polyAppend (polyOffset hm)
    (polyPack (polyPack (polyConst (bitEncode ((1, 2, 1, 1) : Edge))) (polyAppend (hs 0) (hs 1)))
      (polyConst (bitEncode ((1, 2, 1) : ℕ × ℕ × ℕ))))
  have hz : IsPolyTime skipZero := polyBlocks _ _ _
  exact polyIte polyUndelimitBlocksIsSome (hz.comp he) (polyConst [])

/-- **SAT reduces to UNDIRECTED FLOW WITH LOWER BOUNDS when non-integral flows are allowed.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND37], comment; Itai (1978). -/
public theorem satDec_polyManyOneRed_undirectedFlowWithLowerBoundsNonIntegral :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonIntegralDec :=
  (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨convertList, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral
