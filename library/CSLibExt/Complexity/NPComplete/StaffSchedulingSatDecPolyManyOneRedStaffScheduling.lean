/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StaffSchedulingDefs
public import CSLibExt.Complexity.NPComplete.StaffScheduling
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to STAFF SCHEDULING

This module proves `satDec_polyManyOneRed_staffScheduling` by encoding vertex covers as
worker schedules. Each edge gets a required column and an unrequired complementary column.
An additional unrequired column makes the dimensions positive even for an edgeless graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def incident (v : ℕ) (e : ℕ × ℕ) : Bool := decide (v = e.1 ∨ v = e.2)

private def row (es : Edges) (v : ℕ) : Bits :=
  true :: es.flatMap fun e => [incident v e, !incident v e]

private def requirements (es : Edges) : List ℕ :=
  0 :: es.flatMap fun _ => [1, 0]

private def instanceOf (N : ℕ) (es : Edges) (k : ℕ) : StaffSchedulingInstance :=
  (2 * es.length + 1, es.length + 1, List.ofFn (fun v : Fin N => row es v.val),
    requirements es, k)

private theorem paired_length {α : Type} (es : Edges) (f g : ℕ × ℕ → α) :
    (es.flatMap fun e => [f e, g e]).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]; omega

private theorem paired_get {α : Type} (es : Edges) (f g : ℕ × ℕ → α) (d : α)
    (q : ℕ) (hq : q < es.length) :
    (es.flatMap fun e => [f e, g e]).getD (2 * q) d = f (es.getD q (0, 0)) ∧
    (es.flatMap fun e => [f e, g e]).getD (2 * q + 1) d = g (es.getD q (0, 0)) := by
  induction es generalizing q with
  | nil => simp at hq
  | cons e es ih =>
    cases q with
    | zero => simp
    | succ q => simpa [Nat.mul_add, Nat.add_assoc] using ih q (by simpa using hq)

private theorem row_count (es : Edges) (v : ℕ) : (row es v).count true = es.length + 1 := by
  have h : (es.flatMap fun e => [incident v e, !incident v e]).count true = es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => cases h : incident v e <;> simp [h, ih]
  simp [row, h]

private theorem instance_wellFormed (N : ℕ) (es : Edges) (k : ℕ) :
    WellFormed (instanceOf N es k) := by
  refine ⟨by simp [instanceOf], by simp [instanceOf], by simp [instanceOf]; omega, ?_, ?_⟩
  · intro c hc
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨by simp [row, instanceOf, Nat.mul_comm], row_count es v.val⟩
  · simp [instanceOf, requirements, Nat.mul_comm]

private theorem requirements_even (es : Edges) (q : ℕ) :
    (es.flatMap fun _ => [(1 : ℕ), 0]).getD (2 * q + 1) 0 = 0 := by
  induction es generalizing q with
  | nil => simp
  | cons e es ih =>
      cases q with
      | zero => rfl
      | succ q =>
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_add,
          Nat.mul_one, Nat.add_assoc, List.getD_cons_succ] using ih q

private theorem feasible_iff (N : ℕ) (es : Edges) (k : ℕ) :
    StaffSchedulingFeasible (instanceOf N es k) ↔
      ∃ S : Finset (Fin N), S.card ≤ k ∧
        ∀ e ∈ es, ∃ v ∈ S, incident v.val e = true := by
  classical
  let cs := List.ofFn (fun v : Fin N => row es v.val)
  have hlen : cs.length = N := List.length_ofFn
  have hget (v : Fin cs.length) : cs.get v = row es v.val := by simp [cs]
  change (∃ f : Fin cs.length → ℕ, (∑ v, f v) ≤ k ∧
    ∀ j < 2 * es.length + 1, (requirements es).getD j 0 ≤
      ∑ v, f v * (if (cs.get v).getD j false then 1 else 0)) ↔ _
  rw [← hlen]
  simp only [hget]
  constructor
  · rintro ⟨f, hk, h⟩
    let S := Finset.univ.filter fun v => 0 < f v
    have hc : S.card ≤ ∑ v, f v := by
      calc
        S.card = ∑ v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, f v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v, f v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    refine ⟨S, hc.trans hk, fun e he => ?_⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp he
    have hd : es.getD q (0, 0) = e := by rw [List.getD_eq_getElem es (0, 0) hq, hqe]
    have hr := (paired_get es (fun _ => (1 : ℕ)) (fun _ => 0) 0 q hq).1
    have hrow (v : Fin cs.length) := (paired_get es (incident v.val) (fun e => !incident v.val e)
      false q hq).1
    have hp := h (2 * q + 1) (by omega)
    simp only [requirements, row, List.getD_cons_succ, hr, hrow, hd] at hp
    obtain ⟨v, _, hv⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ v : Fin cs.length,
      f v * (if incident v.val e then 1 else 0) by omega)
    have hi : incident v.val e = true := by cases hi : incident v.val e <;> simp_all
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    simpa [hi] using hv
  · rintro ⟨S, hk, hs⟩
    let f := fun v : Fin cs.length => if v ∈ S then (1 : ℕ) else 0
    refine ⟨f, by simpa [f, Finset.sum_boole] using hk, fun j hj => ?_⟩
    cases j with
    | zero => simp [requirements]
    | succ j =>
      rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
      · have hq : q < es.length := by omega
        have hr := (paired_get es (fun _ => (1 : ℕ)) (fun _ => 0) 0 q hq).1
        have he : es.getD q (0, 0) ∈ es := by
          rw [List.getD_eq_getElem es (0, 0) hq]
          exact List.getElem_mem hq
        obtain ⟨v, hv, hi⟩ := hs _ he
        have hb := (paired_get es (incident v.val) (fun e => !incident v.val e) false q hq).1
        have hl : 1 ≤ f v * (if (row es v.val).getD (2 * q + 1) false then 1 else 0) := by
          simp only [row, List.getD_cons_succ, hb, hi, f, ite_true, hv, mul_one, le_refl]
        rw [requirements, List.getD_cons_succ, hr]
        exact hl.trans (Finset.single_le_sum (f := fun v : Fin cs.length =>
          f v * (if (row es v.val).getD (2 * q + 1) false then 1 else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      · rw [requirements, List.getD_cons_succ, requirements_even]
        exact Nat.zero_le _

private theorem graph_cover_iff {N n k : ℕ} {bits : Bits} (hn : n ≤ N) (hk : k ≤ n)
    (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      StaffSchedulingFeasible (instanceOf N (edgesOfBits n bits) k) := by
  classical
  rw [feasible_iff]
  let emb : Fin n ↪ Fin N := ⟨fun v => ⟨v.val, v.isLt.trans_le hn⟩,
    fun _ _ h => Fin.ext (congrArg (fun v : Fin N => v.val) h)⟩
  have edge (u v : Fin n) (h : (toGraph n bits).Adj u v) :
      (min u.val v.val, max u.val v.val) ∈ edgesOfBits n bits := by
    have hne : u.val ≠ v.val := fun he => h.1 (Fin.ext he)
    have hlt : min u.val v.val < max u.val v.val := by omega
    have hmax : max u.val v.val < n := by omega
    apply (mem_edges hb hlt hmax).mpr
    simpa only [adjBits, min_eq_left (min_le_max : min u.val v.val ≤ max u.val v.val),
      max_eq_right (min_le_max : min u.val v.val ≤ max u.val v.val)] using h.2
  constructor
  · rintro ⟨s, hcard, hcover⟩
    refine ⟨s.map emb, by simp [hcard], fun e he => ?_⟩
    obtain ⟨helt, hen⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨e.1, helt.trans hen⟩ ⟨e.2, hen⟩ :=
      ⟨by intro h; exact helt.ne (Fin.val_eq_of_eq h), (mem_edges hb helt hen).mp he⟩
    rcases hcover hadj with hu | hv
    · exact ⟨emb ⟨e.1, helt.trans hen⟩, Finset.mem_map.mpr ⟨_, hu, rfl⟩,
        by simp only [incident, decide_eq_true_eq]; exact Or.inl rfl⟩
    · exact ⟨emb ⟨e.2, hen⟩, Finset.mem_map.mpr ⟨_, hv, rfl⟩,
        by simp only [incident, decide_eq_true_eq]; exact Or.inr rfl⟩
  · rintro ⟨S, hcard, hcover⟩
    let s := Finset.univ.filter fun v : Fin n => emb v ∈ S
    have hsub : s.map emb ⊆ S := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hu).2
    have hc' : s.card ≤ S.card := by simpa using Finset.card_le_card hsub
    have hc : s.card ≤ k := hc'.trans hcard
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hc (by simpa using hk)
    refine ⟨t, ht, fun u v huv => ?_⟩
    obtain ⟨w, hw, hi⟩ := hcover _ (edge u v huv)
    simp only [incident, decide_eq_true_eq] at hi
    have hu : w.val = u.val ∨ w.val = v.val := by omega
    rcases hu with hu | hv
    · left
      apply hst
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by convert hw using 1; exact Fin.ext hu.symm⟩
    · right
      apply hst
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by convert hw using 1; exact Fin.ext hv.symm⟩

private theorem polyBinaryLength : IsPolyTime fun x : Bits => encodeNat x.length := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ x, firstFrame (delimit x) = x from
    fun x => by simpa using firstFrame_delimit x []] using h

private theorem marks_encode (es : Edges) (m : Bits) :
    marks m (bitEncode es) = (List.replicate es.length m).flatten := by
  change marks m ((es.map bitEncode).map delimit).flatten = _
  rw [marks_frames, List.length_map]

private def rawIncident (v e : Bits) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame e) ∨ decodeNat v = decodeNat (afterFrame e))

private theorem rawIncident_decode (v p : Bits) (e : ℕ × ℕ)
    (h : bitDecode p = some e) : rawIncident v p = incident (decodeNat v) e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  have ha' : decodeNat (firstFrame p) = e.1 := by
    change some (decodeNat (firstFrame p)) = some e.1 at ha
    exact Option.some.inj ha
  have hb' : decodeNat (afterFrame p) = e.2 := by
    change some (decodeNat (afterFrame p)) = some e.2 at hb
    exact Option.some.inj hb
  simp [rawIncident, incident, ha', hb']

private def pairChunk (b : Bool) : Bits := [true, b, false, true, !b, false]

private def rawRow (v es : Bits) : Bits :=
  [true, true, false] ++ (List.range (marks [false] es).length).flatMap fun q =>
    pairChunk (rawIncident v (frameAt (encodeNat q) es))

private theorem polyRawRow : IsPolyTime fun s => rawRow (firstFrame s) (afterFrame s) := by
  have hi := polyFirstFrame.comp polyBinaryLength
  have he := polyFrameAt hi (polyAfterFrame.comp polyAfterFrame)
  have hv := polyAfterFrame.comp polyFirstFrame
  have hb := IsPolyTime.combine Bool.or
    (polyNatEq hv (he.comp polyFirstFrame)) (polyNatEq hv (he.comp polyAfterFrame))
  have hp : IsPolyTime fun s => pairChunk (rawIncident (firstFrame (afterFrame s))
      (frameAt (encodeNat (firstFrame s).length) (afterFrame (afterFrame s)))) := by
    convert polyIte hb (polyConst (pairChunk true)) (polyConst (pairChunk false)) using 2 with s
    simp only [pairChunk, rawIncident, Function.comp_def, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs <;> simp_all
  have hp' : IsPolyTime fun s => pairChunk (rawIncident (firstFrame (afterFrame s))
      (frameAt (encodeNat (firstFrame s).length) (afterFrame (afterFrame s)))) := hp
  have ht := polyTabulate (f := fun i c => pairChunk (rawIncident (firstFrame c)
    (frameAt (encodeNat i.length) (afterFrame c))))
    (polyAfterFrame.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))
    (polyPack polyFirstFrame polyAfterFrame) hp'
  unfold rawRow
  simpa only [marks, Function.comp_def, List.length_replicate,
    firstFrame_delimit, afterFrame_delimit] using
    polyAppend (polyConst [true, true, false]) ht

private theorem range_get (es : Edges) :
    (List.range es.length).map (fun q => es.getD q (0, 0)) = es := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD, h₂]

private theorem rawRow_encode (v : Bits) (es : Edges) :
    rawRow v (bitEncode es) = bitEncode (row es (decodeNat v)) := by
  have he (q : ℕ) (hq : q ∈ List.range es.length) :
      rawIncident v (frameAt (encodeNat q) (bitEncode es)) =
        incident (decodeNat v) (es.getD q (0, 0)) := by
    apply rawIncident_decode
    rw [List.getD_eq_getElem es (0, 0) (List.mem_range.mp hq)]
    simpa only [decode_encodeNat] using
      frameAt_decode (bitDecode_bitEncode es)
        (show decodeNat (encodeNat q) < es.length by simpa using List.mem_range.mp hq)
  have hflat : (List.range es.length).flatMap (fun q =>
      pairChunk (rawIncident v (frameAt (encodeNat q) (bitEncode es)))) =
      es.flatMap (fun e => pairChunk (incident (decodeNat v) e)) := by
    calc
      _ = (List.range es.length).flatMap (fun q =>
          pairChunk (incident (decodeNat v) (es.getD q (0, 0)))) := by
        simp only [List.flatMap_def]
        apply congrArg List.flatten
        exact List.map_congr_left fun q hq => congrArg pairChunk (he q hq)
      _ = _ := by
        conv_rhs => rw [← range_get es]
        rw [List.flatMap_map]
  rw [rawRow, marks_encode, List.flatten_replicate_singleton, List.length_replicate, hflat]
  simp only [row, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
  congr 1
  clear he hflat
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ← ih]
    rfl

private def rawRows (x : Bits) : Bits :=
  (List.range (x.length + 1)).flatMap fun v =>
    delimit (rawRow (encodeNat v) (firstFrame (afterFrame (cliqueToDensest x))))

private theorem polyRawRows : IsPolyTime rawRows := by
  have hc := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have he := (hc.comp polyAfterFrame).comp polyFirstFrame
  have hn : IsPolyTime fun x : Bits => x ++ [false] :=
    polyAppend ⟨Turing.idComputableInPolyTime bitEncode⟩ (polyConst [false])
  have hp := (polyPack (polyFirstFrame.comp polyBinaryLength) polyAfterFrame).comp
    (polyRawRow.comp polyDelimit)
  have hp' : IsPolyTime fun s => delimit (rawRow (encodeNat (firstFrame s).length)
      (afterFrame s)) := by simpa only [Function.comp_def, firstFrame_delimit,
        afterFrame_delimit] using hp
  unfold rawRows
  convert polyTabulate (f := fun i es => delimit (rawRow (encodeNat i.length) es))
    hn he hp' using 1
  funext x
  simp only [List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, Function.comp_def, Nat.zero_add]

private def rawRequirements (es : Bits) : Bits := [false] ++ marks [true, true, false, false] es

private theorem rawRequirements_encode (es : Edges) :
    rawRequirements (bitEncode es) = bitEncode (requirements es) := by
  rw [rawRequirements, marks_encode]
  simp only [requirements, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons,
      List.flatMap_cons, List.cons_append, List.nil_append,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ← ih]
    rfl

private theorem tuple_bits (n : ℕ) (es : Edges) (k t : ℕ) :
    bitEncode (n, es, k, t) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat t)) := rfl

private def rawInstance (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let es := firstFrame (afterFrame y)
  let m := encodeNat ((marks [false, false] es).length + 1)
  let k := encodeNat ((marks [false] es).length + 1)
  delimit m ++ (delimit k ++ (delimit (rawRows x) ++
    (delimit (rawRequirements es) ++ firstFrame (afterFrame (afterFrame y)))))

private theorem polyRawInstance : IsPolyTime rawInstance := by
  have hc := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have he := (hc.comp polyAfterFrame).comp polyFirstFrame
  have hm (m : Bits) := ((polyAppend (he.comp (polyBlocks [] (fun _ => []) (fun _ => m)))
    (polyConst [false])).comp polyBinaryLength)
  have hr : IsPolyTime fun x => rawRequirements (firstFrame (afterFrame (cliqueToDensest x))) :=
    polyAppend (polyConst [false]) (he.comp (polyBlocks _ _ _))
  unfold rawInstance
  simpa only [marks, Function.comp_def, List.length_append, List.length_cons,
    List.length_nil] using
    polyPack (hm [false, false]) (polyPack (hm [false]) (polyPack polyRawRows
      (polyPack hr (((hc.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame))))

private theorem rawInstance_encode (k n : ℕ) (bits : Bits)
    (hb : bits.length = (pairs n).length) :
    rawInstance (encodeKG k n bits) =
      bitEncode (instanceOf ((encodeKG k n bits).length + 1) (edgesOfBits n bits) k) := by
  have hy : cliqueToDensest (encodeKG k n bits) =
      bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
    simp [cliqueToDensest, hb]
  have hrows : rawRows (encodeKG k n bits) = bitEncode
      (List.ofFn fun v : Fin ((encodeKG k n bits).length + 1) =>
        row (edgesOfBits n bits) v.val) := by
    rw [rawRows, hy, tuple_bits, afterFrame_delimit, firstFrame_delimit]
    simp only [rawRow_encode, decode_encodeNat]
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.ofFn_eq_map,
      List.flatMap_map]
    have coe (N : ℕ) : (List.finRange N).map Fin.val = List.range N := by
      apply List.ext_getElem <;> simp
    rw [← coe, List.flatMap_map]
  have hm (m : Bits) := marks_encode (edgesOfBits n bits) m
  simp only [rawInstance, hy, tuple_bits, firstFrame_delimit, afterFrame_delimit]
  change delimit (encodeNat ((marks [false, false] (bitEncode (edgesOfBits n bits))).length + 1)) ++
    (delimit (encodeNat ((marks [false] (bitEncode (edgesOfBits n bits))).length + 1)) ++
    (delimit (rawRows (encodeKG k n bits)) ++ (delimit (rawRequirements
      (bitEncode (edgesOfBits n bits))) ++ encodeNat k))) = _
  rw [hm, hm, List.length_flatten, List.map_replicate, List.sum_replicate,
    List.length_flatten, List.map_replicate, List.sum_replicate, rawRequirements_encode, hrows]
  simp only [List.length_cons, List.length_nil, nsmul_eq_mul, Nat.cast_id,
    Nat.zero_add, one_mul, Nat.mul_comm]
  rfl

private def reduce (x : Bits) : Bits :=
  let y := cliqueToDensest x
  if y.isEmpty then [] else
    if decodeNat (firstFrame (afterFrame (afterFrame y))) ≤ decodeNat (firstFrame y)
    then rawInstance x else []

private theorem polyReduce : IsPolyTime reduce := by
  have hc := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hk := ((hc.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hn := hc.comp polyFirstFrame
  have ht := polyNotB (polyNatLt hn hk)
  convert polyIte (hc.comp polyIsEmpty) (polyConst [])
    (polyIte ht polyRawInstance (polyConst [])) using 2 with x
  simp only [reduce, Function.comp_def]
  congr 1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

private theorem reduce_correct (x : Bits) : vertexCoverDec x = staffSchedulingDec (reduce x) := by
  classical
  have hnone : staffSchedulingDec [] = false := rfl
  cases hd : decodeKG x with
  | none => simp [vertexCoverDec, kgDec_of_decodeKG_eq_none hd, reduce, cliqueToDensest, hd, hnone]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hd
    by_cases hb : bits.length = (pairs n).length
    · have hy : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, hb]
      have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hy, tuple_bits, List.isEmpty_eq_false_iff]
        intro h
        have := congrArg List.length h
        simp only [List.length_append, length_delimit, List.length_nil] at this
        omega
      by_cases hk : k ≤ n
      · rw [reduce]
        dsimp only
        rw [hne]
        simp only [Bool.false_eq_true, ite_false, hy, tuple_bits, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat]
        change vertexCoverDec _ = staffSchedulingDec
          (if k ≤ n then rawInstance _ else [])
        rw [ite_eq_left hk, rawInstance_encode k n bits hb, Bool.eq_iff_iff]
        simp only [vertexCoverDec, kgDec_encodeKG_eq_true, hb, true_and, staffSchedulingDec,
          bitDecode_bitEncode, decide_eq_true_eq, instance_wellFormed, true_and]
        exact graph_cover_iff (by simp [encodeKG]; omega) hk hb
      · rw [reduce]
        dsimp only
        rw [hne]
        simp only [Bool.false_eq_true, ite_false, hy, tuple_bits, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat]
        change vertexCoverDec _ = staffSchedulingDec
          (if k ≤ n then rawInstance _ else [])
        rw [ite_eq_right hk, hnone, Bool.eq_false_iff]
        intro ht
        have ht' := (kgDec_encodeKG_eq_true (P := fun n k G =>
          ∃ s : Finset (Fin n), s.card = k ∧ G.IsVertexCover (s : Set (Fin n)))).mp ht
        obtain ⟨s, hs, _⟩ := ht'.2
        have := Finset.card_le_univ s
        simp only [Fintype.card_fin, hs] at this
        exact hk this
    · have he : reduce (encodeKG k n bits) = [] := by simp [reduce, cliqueToDensest, hb]
      rw [he, hnone, Bool.eq_false_iff]
      simp [vertexCoverDec, kgDec_encodeKG_eq_true, hb]

end Helpers

/-- **SAT reduces to STAFF SCHEDULING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS20] (Garey and Johnson,
unpublished). -/
public theorem satDec_polyManyOneRed_staffScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec staffSchedulingDec := by
  exact (Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    (Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec.trans
      Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec)).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling
