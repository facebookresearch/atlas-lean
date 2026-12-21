/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD

/-!
# Writing the singleton-cover table in polynomial time

The input-dependent list of extra supports need only be available as a concatenation of
self-delimiting Boolean rows. Count these frames, then use the position of each frame to
write its private tag. The final output has the canonical encoding of a minimum-DNF instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover

open BitstringEncoding ComplexityTheory Cslib.Complexity
open PolynomialEncoding StreamScan FrameLoop
open KeyTheorems.PHCollapse (polyEncode polyConst)

private abbrev Word := List Bool

/-- Membership of an index in a support depending on a bit string is polynomial-time testable.
The input is a self-delimiting frame whose length in payload bits gives the index, followed by
the bit string. On incomplete frames use `firstFrame` and `afterFrame` as on complete frames. -/
@[expose] public def PolySupport (s : List Bool → Finset ℕ) : Prop :=
  IsPolyTime fun w => decide ((firstFrame w).length ∈ s (afterFrame w))

public theorem PolySupport.empty : PolySupport (fun _ => ∅) := by
  have h := polyHead (polyConst [])
  simpa [PolySupport] using h

public theorem PolySupport.insert {s : List Bool → Finset ℕ} {a : List Bool → ℕ}
    (ha : PolyCount a) (hs : PolySupport s) : PolySupport (fun w => insert (a w) (s w)) := by
  have he := (PolyCount.length polyFirstFrame).eq
    (show PolyCount (fun w => a (afterFrame w)) from polyAfterFrame.comp ha)
  unfold PolySupport at *
  convert IsPolyTime.combine Bool.or he hs using 2 with w
  simp

public theorem PolySupport.write {s : List Bool → Finset ℕ} {n : List Bool → ℕ}
    (hn : PolyCount n) (hs : PolySupport s) : IsPolyTime (fun w => row (n w) (s w)) := by
  unfold PolySupport at hs
  simp only [row, List.map_eq_flatMap]
  exact polyFlatMapRange (f := fun w i => [decide (i ∈ s w)]) hn (hs.comp isPolyTime_singleton)

private theorem extend_rows {s : Finset ℕ} {r : ℕ} (hs : s ⊆ Finset.range r) (m j : ℕ) :
    row (r + m) s = row r s ++ row m ∅ ∧
      row (r + m) (insert (r + j) s) = row r s ++ row m {j} := by
  have h (i : ℕ) : r + i ∉ s := fun hi => by
    have := Finset.mem_range.mp (hs hi)
    omega
  simp only [row, List.range_add, List.map_append, List.map_map, Function.comp_def]
  constructor
  · congr 1
    exact List.map_congr_left fun i _ => by simp [h]
  · congr 1
    · refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.mp hi
      simp [show i ≠ r + j by omega]
    · exact List.map_congr_left fun i _ => by simp [h]

private def emit (a : Word) := delimit (bitEncode a)

private def pairRows (m j : ℕ) (a : Word) :=
  emit (a ++ row m ∅) ++ emit (a ++ row m {j})

private theorem encode_table (r k : ℕ) (d : List (Finset ℕ)) (hd : ∀ s ∈ d, s ⊆ Finset.range r) :
    bitEncode (table r k d) =
      delimit (bitEncode (r + d.length)) ++ (delimit
        ((List.range r).flatMap (fun i => emit (row (r + d.length) {i})) ++
         (List.range d.length).flatMap fun j => pairRows d.length j ((d.map (row r)).getD j []))
        ++ bitEncode (k + d.length)) := by
  change delimit (bitEncode (r + d.length)) ++
    (delimit (bitEncode ((supports r d).map (row (r + d.length)))) ++ bitEncode (k + d.length)) = _
  rw [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map, supports, List.flatMap_append,
    List.flatMap_map, List.flatMap_assoc]
  congr 4
  refine List.flatMap_congr fun j hj => ?_
  have hj' := List.mem_range.mp hj
  obtain ⟨h₁, h₂⟩ := extend_rows (hd _ (List.getElem_mem hj')) d.length j
  simp only [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ []
    (show j < (d.map (row r)).length by simpa using hj'), List.getElem_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, h₁, h₂, pairRows, emit]

private theorem polyPairRows {m j : Word → ℕ} {a : Word → Word} (hm : PolyCount m)
    (hj : PolyCount j) (ha : IsPolyTime a) : IsPolyTime fun w => pairRows (m w) (j w) (a w) := by
  have h₁ := PolySupport.write hm PolySupport.empty
  have h₂ := PolySupport.write hm (PolySupport.insert hj PolySupport.empty)
  exact polyAppend (((polyAppend ha h₁).comp polyEncode).comp polyDelimit)
    (((polyAppend ha h₂).comp polyEncode).comp polyDelimit)

/-- If the two counts `r` and `k` can be written in unary in polynomial time and the list
`d` of extra supports below `r` can be written in polynomial time as a concatenation of
self-delimiting length-`r` rows, then the canonical encoding of the corresponding singleton
cover table can be written in polynomial time. All inputs and outputs are bit strings with
the canonical bitstring encoding. -/
public theorem poly_table {r k : List Bool → ℕ} {d : List Bool → List (Finset ℕ)}
    (hr : PolyCount r) (hk : PolyCount k) (hd : ∀ w, ∀ s ∈ d w, s ⊆ Finset.range (r w))
    (hp : IsPolyTime fun w => (d w).flatMap fun s => delimit (row (r w) s)) :
    IsPolyTime (fun w => bitEncode (table (r w) (k w) (d w))) := by
  let rows := fun w => (d w).map (row (r w))
  have hf : IsPolyTime (fun w => ((rows w).map delimit).flatten) := by
    simpa only [rows, List.map_map, Function.comp_def, List.flatMap_def] using hp
  have hm : PolyCount (fun w => (d w).length) := by
    have hscan : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
    simpa only [Function.comp_def, FrameMap.frameMarks_frames, List.length_replicate,
      rows, List.length_map] using PolyCount.length (hf.comp hscan)
  have hn := hr.add hm
  have hi := PolyCount.length polyFirstFrame
  have h₁ : IsPolyTime (fun w => (List.range (r w)).flatMap
      (fun i => emit (row (r w + (d w).length) {i}))) := by
    apply polyFlatMapRange (f := fun w i => emit (row (r w + (d w).length) {i})) hr
    have hrow := PolySupport.write
      (show PolyCount (fun w => r (afterFrame w) + (d (afterFrame w)).length) from
        polyAfterFrame.comp hn) (PolySupport.insert hi PolySupport.empty)
    exact (hrow.comp polyEncode).comp polyDelimit
  have h₂ : IsPolyTime (fun w => (List.range (d w).length).flatMap
      fun j => pairRows (d w).length j ((rows w).getD j [])) := by
    apply polyFlatMapRange (f := fun w j => pairRows (d w).length j ((rows w).getD j [])) hm
    apply polyPairRows (show PolyCount (fun w => (d (afterFrame w)).length) from
      polyAfterFrame.comp hm) hi
    simpa only [Function.comp_def, frameAt, undelimitBlocks_flatten_delimit,
      BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using
      polyFrameAt hi.binary (polyAfterFrame.comp hf)
  convert polyPack hn.binary (polyPack (polyAppend h₁ h₂) (hk.add hm).binary) using 2 with w
  exact encode_table _ _ _ (hd w)

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover
