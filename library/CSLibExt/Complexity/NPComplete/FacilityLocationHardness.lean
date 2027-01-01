/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FacilityLocationDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# SAT reduces to FACILITY LOCATION

The chain is SAT → CLIQUE → INDEPENDENT SET → VERTEX COVER → FACILITY LOCATION.
For the last step, open a facility at a vertex for one unit. Each edge is a client that can
use either endpoint for free; every other assignment costs more than the whole budget `k`.
A solution therefore uses a vertex cover of size at most `k`. The language `Karp.vertexCoverDec`
asks for exactly `k` vertices, so we reject `k > n` and otherwise extend the cover if necessary.

We reuse `cliqueToDensest` to validate the graph encoding and list the edges. The unary vertex
count and the number of edge frames bound the two loops that write the cost matrix.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FacilityLocation

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### Edge clients and their assignments -/

private def row (n k : ℕ) (e : ℕ × ℕ) : List ℕ :=
  (List.range n).map fun j => if j = e.1 ∨ j = e.2 then 0 else k + 1

private def fromEdges (n k : ℕ) (es : List (ℕ × ℕ)) : FacilityLocationInstance :=
  (List.replicate n 1, es.map (row n k), k)

private theorem assignmentCost {n k c j : ℕ} {es : List (ℕ × ℕ)} (hc : c < es.length)
    (hj : j < n) :
    ((es.map (row n k)).getD c []).getD j 0 =
      if j = es[c].1 ∨ j = es[c].2 then 0 else k + 1 := by
  rw [List.getD_eq_getElem (es.map (row n k)) [] (by simpa using hc), List.getElem_map, row,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

private theorem openingCost {n : ℕ} {used : List ℕ} (hu : ∀ j ∈ used, j < n) :
    (used.map fun j => (List.replicate n 1).getD j 0).sum = used.length := by
  rw [List.map_eq_replicate_iff.mpr (fun j hj => List.getD_replicate 1 (hu j hj))]
  simp

private theorem feasibleOfCover {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {s : Finset (Fin n)} (hs : s.card = k)
    (hcov : (toGraph n bits).IsVertexCover (s : Set (Fin n))) :
    FacilityLocationFeasible (fromEdges n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let S := s.image Fin.val
  let pick (e : ℕ × ℕ) := if e.1 ∈ S then e.1 else e.2
  let a := es.map pick
  have picked (j : ℕ) (hj : j ∈ a) : j ∈ S := by
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hu, hv⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨u, hu.trans hv⟩ ⟨v, hv⟩ :=
      ⟨fun h => hu.ne (congrArg Fin.val h), (mem_edges hb hu hv).mp he⟩
    have h : u ∈ S ∨ v ∈ S := (hcov ha).imp (Finset.mem_image_of_mem Fin.val)
      (Finset.mem_image_of_mem Fin.val)
    dsimp only [pick]
    split
    · assumption
    · exact h.resolve_left (by assumption)
  have bound (j : ℕ) (hj : j ∈ a) : j < n := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (picked j hj)
    exact v.isLt
  have len : a.length = es.length := List.length_map _
  have occurs (c : ℕ) (hc : c < es.length) : a.getD c 0 ∈ a := by
    rw [List.getD_eq_getElem _ _ (len.symm ▸ hc)]
    exact List.getElem_mem _
  simp only [FacilityLocationFeasible, fromEdges, List.length_map, List.length_replicate]
  refine ⟨a, len, fun c hc => bound _ (occurs c hc), a.dedup, List.nodup_dedup _, ?_,
    fun c hc => List.mem_dedup.mpr (occurs c hc), ?_⟩
  · intro j hj
    obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.mp (List.mem_dedup.mp hj)
    exact ⟨c, len ▸ hc, (List.getD_eq_getElem _ _ hc).trans he⟩
  · rw [openingCost (fun j hj => bound j (List.mem_dedup.mp hj)), Finset.sum_eq_zero, add_zero]
    · rw [← List.toFinset_card_of_nodup (List.nodup_dedup a), List.toFinset_dedup]
      have sub : a.toFinset ⊆ S := fun j hj => picked j (List.mem_toFinset.mp hj)
      exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans hs.le)
    · intro c hc
      have hc' := Finset.mem_range.mp hc
      rw [assignmentCost hc' (bound _ (occurs c hc')), ite_eq_left]
      simp only [a, es, List.getD_eq_getElem _ _ (show c < a.length by rwa [len]),
        List.getElem_map]
      unfold pick
      split <;> simp

private theorem coverOfFeasible {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n)
    (hf : FacilityLocationFeasible (fromEdges n k (edgesOfBits n bits))) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  simp only [FacilityLocationFeasible, fromEdges, List.length_map, List.length_replicate] at hf
  obtain ⟨a, _, ha, used, hd, hused, hmem, hcost⟩ := hf
  have bound (j : ℕ) (hj : j ∈ used) : j < n := by
    obtain ⟨c, hc, rfl⟩ := hused j hj
    exact ha c hc
  rw [openingCost bound] at hcost
  let t := Finset.univ.filter fun i : Fin n => i.val ∈ used
  have ht : t.card ≤ k := by
    have h : t.image Fin.val ⊆ used.toFinset := by
      intro j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_image_of_injective t Fin.val_injective]
    exact (Finset.card_le_card h).trans ((List.toFinset_card_of_nodup hd).le.trans
      (Nat.le_of_add_right_le hcost))
  obtain ⟨s, hts, _, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht
    (by simpa using hk)
  have hit (i j : Fin n) (hij : i < j) (haij : (toGraph n bits).Adj i j) : i ∈ s ∨ j ∈ s := by
    have he := (mem_edges hb hij j.isLt).mpr haij.2
    obtain ⟨c, hc, heq⟩ := List.mem_iff_getElem.mp he
    have hle := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)).trans
      (Nat.le_of_add_left_le hcost)
    rw [assignmentCost hc (ha c hc), heq] at hle
    split at hle
    · rename_i h
      change a.getD c 0 = i.val ∨ a.getD c 0 = j.val at h
      have hu := hmem c hc
      rcases h with hi | hj
      · exact Or.inl (hts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hu⟩))
      · exact Or.inr (hts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hu⟩))
    · exact False.elim (Nat.not_succ_le_self k hle)
  refine ⟨s, hs, fun {i j} h => ?_⟩
  rcases lt_or_gt_of_ne h.ne with hij | hji
  · exact hit i j hij h
  · exact (hit j i hji h.symm).symm

/-! ### Polynomial time on bit strings -/

open Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

-- The scan skips the first header, emits one zero per vertex from the second
-- header, then ignores the adjacency bits. Its output length bounds the column loop.
private def countStep : Option Bool → Bool → Option Bool × List Bool
  | some false, b => (some (!b), [])
  | some true, true => (some true, [false])
  | some true, false | none, _ => (none, [])

private def columns := scan countStep (fun _ => []) (some false)

private theorem columns_length (k n : ℕ) (bits : List Bool) :
    (columns (encodeKG k n bits)).length = n := by
  have done : scan countStep (fun _ => []) none bits = [] := by
    induction bits <;> simp_all [scan, countStep]
  unfold columns encodeKG
  induction k with
  | succ k ih => exact ih
  | zero =>
    change (scan countStep (fun _ => []) (some true)
      (List.replicate n true ++ false :: bits)).length = n
    induction n with
    | zero => exact congrArg List.length done
    | succ n ih => exact congrArg Nat.succ ih

-- Read the indexed edge from the list produced by `cliqueToDensest`.
private def readEdges (xs : List Bool) : List (ℕ × ℕ) :=
  (List.range (frameMarks xs).length).map fun i =>
    let p := frameAt (encodeNat i) xs
    (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readEdges_encode (es : List (ℕ × ℕ)) : readEdges (bitEncode es) = es := by
  change readEdges ((es.map bitEncode).map delimit).flatten = es
  simp only [readEdges, frameMarks_frames, List.length_replicate, List.length_map, frameAt,
    undelimitBlocks_flatten_delimit, decode_encodeNat]
  refine Eq.trans ?_ (EmitClique.map_getD_range es (0, 0))
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getD_eq_getElem _ _ hi']
  change (decodeNat (firstFrame (delimit (encodeNat es[i].1) ++ encodeNat es[i].2)),
    decodeNat (afterFrame (delimit (encodeNat es[i].1) ++ encodeNat es[i].2))) = es[i]
  simp

-- `polyFlatMapRange` supplies a unary index in its first frame.
private theorem polyIndex : IsPolyTime fun s => encodeNat (firstFrame s).length := by
  have one (x : List Bool) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simpa only [Function.comp_def, one] using
    (polyFirstFrame.comp polyFramedLength).comp polyFirstFrame

-- The inner loop compares a column index with the two endpoints.
private theorem polyRow {ns ks p : List Bool → List Bool} (hn : IsPolyTime ns)
    (hk : IsPolyTime ks) (hp : IsPolyTime p) :
    IsPolyTime fun x => bitEncode (row (ns x).length (decodeNat (ks x))
      (decodeNat (firstFrame (p x)), decodeNat (afterFrame (p x)))) := by
  simp only [row, bitEncode_eq_flatMap, List.flatMap_map, BinaryNatEncoding.bitEncode_nat]
  apply polyFlatMapRange
  · simpa only [Function.comp_def, Polynomial.eval_X] using hn.comp (polySize Polynomial.X)
  have he := polyAfterFrame.comp hp
  have hit := (polyNatEq polyIndex (he.comp polyFirstFrame)).combine Bool.or
    (polyNatEq polyIndex (he.comp polyAfterFrame))
  have large := polyEncodeAdd (polyAfterFrame.comp hk) (polyConst (encodeNat 1))
  have h := (polyIte hit (polyConst (encodeNat 0)) large).comp polyDelimit
  simpa only [Function.comp_def, decode_encodeNat, Bool.or_eq_true, decide_eq_true_eq,
    apply_ite encodeNat] using h

-- The outer loop emits one framed row per edge, next to the unit costs and budget.
private theorem polyInstance {ns ks xs : List Bool → List Bool} (hn : IsPolyTime ns)
    (hk : IsPolyTime ks) (hx : IsPolyTime xs) :
    IsPolyTime fun x =>
      bitEncode (fromEdges (ns x).length (decodeNat (ks x)) (readEdges (xs x))) := by
  change IsPolyTime fun x => delimit (bitEncode (List.replicate (ns x).length (1 : ℕ))) ++
    (delimit (bitEncode ((readEdges (xs x)).map (row (ns x).length (decodeNat (ks x))))) ++
      encodeNat (decodeNat (ks x)))
  apply polyPack
  · have h := polyFlatMapRange (n := fun x => (ns x).length)
      (f := fun _ _ => delimit (encodeNat 1))
      (by simpa only [Function.comp_def, Polynomial.eval_X] using hn.comp (polySize Polynomial.X))
      (polyConst _)
    simpa only [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat, List.flatMap_def,
      List.map_replicate, List.map_const', List.length_range] using h
  apply polyPack
  · simp only [readEdges, bitEncode_eq_flatMap (_ : List (List ℕ)), List.flatMap_map]
    have hm : IsPolyTime frameMarks := polyScan _ _ _
    apply polyFlatMapRange
    · simpa only [Function.comp_def, Polynomial.eval_X] using
        (hx.comp hm).comp (polySize Polynomial.X)
    have hp := polyFrameAt polyIndex (polyAfterFrame.comp hx)
    exact (polyRow (polyAfterFrame.comp hn) (polyAfterFrame.comp hk) hp).comp polyDelimit
  · simpa only [decode_encodeNat, Nat.add_zero] using polyEncodeAdd hk (polyConst (encodeNat 0))

private def convert (x : List Bool) : List Bool :=
  let y := cliqueToDensest x
  let k := decodeNat (firstFrame (afterFrame (afterFrame y)))
  if y.isEmpty || decide (decodeNat (firstFrame y) < k) then []
  else bitEncode (fromEdges (columns x).length k (readEdges (firstFrame (afterFrame y))))

private theorem polyConvert : IsPolyTime convert := by
  have hy := isPolyTime_cliqueToDensest
  have hr := hy.comp polyAfterFrame
  have hk := (hr.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte ((hy.comp polyIsEmpty).combine Bool.or (polyNatLt (hy.comp polyFirstFrame) hk))
    (polyConst []) (polyInstance (ns := columns) (polyScan _ _ _) hk (hr.comp polyFirstFrame))

private theorem convert_valid (n k : ℕ) (bits : List Bool) (hb : bits.length = (pairs n).length) :
    convert (encodeKG k n bits) = if n < k then []
      else bitEncode (fromEdges n k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  have h : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  simp only [convert, h, afterFrame_delimit, firstFrame_delimit, decode_encodeNat,
    readEdges_encode, columns_length]
  simp [es, List.isEmpty_iff, SSVerify.delimit_ne_nil]

private theorem convert_correct (x : List Bool) :
    vertexCoverDec x = facilityLocationDec (convert x) := by
  have reject (h : cliqueToDensest x = []) : facilityLocationDec (convert x) = false := by
    rw [convert, h]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    by_cases hb : bits.length = (pairs n).length
    · rw [decodeKG_eq_some_iff] at hx
      subst x
      rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb,
        convert_valid n k bits hb]
      split
      · rename_i h
        change _ ↔ false = true
        refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨s, hs, _⟩
        exact h.not_ge (hs ▸ (by simpa using Finset.card_le_univ s : s.card ≤ n))
      · rename_i h
        have hw : WellFormed (fromEdges n k (edgesOfBits n bits)) := by
          intro r hr
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
          simp [row, fromEdges]
        simp only [facilityLocationDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
        exact ⟨fun ⟨_, hs, hcov⟩ => feasibleOfCover hb hs hcov, coverOfFeasible hb (le_of_not_gt h)⟩
    · rw [reject (by simp [cliqueToDensest, hx, hb]), decodeKG_eq_some_iff.mp hx]
      simp [Bool.eq_false_iff, vertexCoverDec, kgDec_encodeKG_eq_true, hb]

/-- **SAT reduces to FACILITY LOCATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: G. Cornuéjols, G. L. Nemhauser, and L. A. Wolsey, "The
uncapacitated facility location problem", in P. B. Mirchandani and R. L. Francis, eds., Discrete
Location Theory, Wiley, 1990, 119-171. -/
public theorem satDec_polyManyOneRed_facilityLocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec facilityLocationDec :=
  (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
      ⟨convert, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.FacilityLocation
