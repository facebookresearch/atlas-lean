/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH belongs to NP

A certificate lists a vertex, a slot in `0, …, K` and a nonempty closed interval of bag
indices below the vertex count in each row. Repeated rows for a vertex must agree on its
interval. Each edge must have rows for both endpoints with intersecting intervals. Distinct
vertices with intersecting intervals must use different slots. Isolated vertices need no row.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Pathwidth

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible Graph)

@[expose] public section

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

open Classical in
/-- PATHWIDTH as a decision problem over bitstrings. -/
noncomputable def pathwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Finset
open MaximumLeafSpanningTree (gcInst gcCheck_eq)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def fits (n k : ℕ) (r : Row) : Bool :=
  !decide (k < r.2.1) && !decide (r.2.2.2 < r.2.2.1) && decide (r.2.2.2 < n)

private def meet (a b : ℕ × ℕ) : Bool := !decide (b.2 < a.1) && !decide (a.2 < b.1)

private def compatible (r s : Row) : Bool :=
  if decide (r.1 = s.1) then
    decide (r.2.2.1 = s.2.2.1) && decide (r.2.2.2 = s.2.2.2)
  else !(decide (r.2.1 = s.2.1) && meet r.2.2 s.2.2)

private def covers (e : Edge) (r s : Row) : Bool :=
  decide (r.1 = e.1) && decide (s.1 = e.2) && meet r.2.2 s.2.2

private def check (i : PathwidthChordalGraphsInstance) (rs : List Row) : Bool :=
  rs.all (fits i.1 i.2.2) && (rs.all fun r => rs.all (compatible r)) &&
    i.2.1.all fun e => rs.any fun r => rs.any (covers e r)

private theorem meet_iff (a b : ℕ × ℕ) : meet a b = true ↔ a.1 ≤ b.2 ∧ b.1 ≤ a.2 := by
  simp [meet]

private theorem fits_iff (n k : ℕ) (r : Row) : fits n k r = true ↔
    r.2.1 ≤ k ∧ r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 < n := by
  simp [fits, and_assoc]

private theorem sound {i : PathwidthChordalGraphsInstance} {rs : List Row}
    (h : check i rs = true) : PathwidthChordalGraphsFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, fits_iff, covers,
    decide_eq_true_eq] at h
  obtain ⟨⟨hf, hc⟩, he⟩ := h
  -- Choose a single row for each vertex; repetitions have identical intervals.
  have select (v : Fin i.1) : ∃ r : Row, r.1 = v.val ∧
      (r ∈ rs ∨ r = (v.val, 0, i.1 + v.val, i.1 + v.val)) ∧
      ∀ s ∈ rs, s.1 = v.val → r.2.2 = s.2.2 := by
    by_cases hv : ∃ r ∈ rs, r.1 = v.val
    · obtain ⟨r, hr, hrv⟩ := hv
      refine ⟨r, hrv, .inl hr, fun s hs hsv => ?_⟩
      have := hc r hr s hs
      simpa [compatible, hrv, hsv, Prod.ext_iff] using this
    · exact ⟨_, rfl, .inr rfl, fun s hs hsv => (hv ⟨s, hs, hsv⟩).elim⟩
  choose row label mem agree using select
  let I (v : Fin i.1) := (row v).2.2
  have bounds (v) : (row v).2.1 ≤ i.2.2 ∧ (I v).1 ≤ (I v).2 ∧ (I v).2 < i.1 + i.1 := by
    unfold I
    rcases mem v with hr | hr
    · obtain ⟨a, b, c⟩ := hf _ hr
      exact ⟨a, b, by omega⟩
    · rw [hr]
      exact ⟨Nat.zero_le _, le_rfl, Nat.add_lt_add_left v.isLt _⟩
  let X (t : Fin (i.1 + i.1)) := univ.filter fun v => (I v).1 ≤ t.val ∧ t.val ≤ (I v).2
  have hit (v t) : v ∈ X t ↔ (I v).1 ≤ t.val ∧ t.val ≤ (I v).2 := by simp [X]
  have both (u v : Fin i.1) (huv : (u.val, v.val) ∈ i.2.1) : ∃ t, u ∈ X t ∧ v ∈ X t := by
    obtain ⟨r, hr, s, hs, ⟨hu, hv⟩, hm⟩ := he _ huv
    have hmeet : meet (I u) (I v) = true := by
      unfold I
      rwa [agree _ _ hr hu, agree _ _ hs hv]
    obtain ⟨a, b⟩ := (meet_iff ..).mp hmeet
    obtain ⟨-, c, d⟩ := bounds u
    obtain ⟨-, f, -⟩ := bounds v
    exact ⟨⟨max (I u).1 (I v).1, (max_le c b).trans_lt d⟩,
      (hit ..).mpr ⟨le_max_left .., max_le c b⟩, (hit ..).mpr ⟨le_max_right .., max_le a f⟩⟩
  refine ⟨_, X, ⟨fun v => ⟨⟨_, (bounds v).2.2⟩, (hit ..).mpr ⟨(bounds v).2.1, le_rfl⟩⟩,
    ?_, ?_⟩, ?_⟩
  · intro u v huv
    change _ ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
    rcases huv.2 with h | h
    · exact both u v h
    · obtain ⟨t, hv, hu⟩ := both v u h
      exact ⟨t, hu, hv⟩
  · intro v t₁ t₂ t₃ h₁ h₂ h₃ h₄
    exact (hit ..).mpr ⟨((hit ..).mp h₃).1.trans h₁, le_trans h₂ ((hit ..).mp h₄).2⟩
  · intro t
    rw [← card_range (i.2.2 + 1)]
    refine card_le_card_of_injOn (fun v => (row v).2.1)
      (fun v _ => mem_range.mpr (Nat.lt_succ_of_le (bounds v).1)) ?_
    intro u hu v hv heq
    have h₁ := (hit u t).mp hu
    have h₂ := (hit v t).mp hv
    unfold I at h₁ h₂
    rcases mem u with a | a <;> rcases mem v with b | b
    · by_contra hne
      have hl : (row u).1 ≠ (row v).1 := by rw [label, label]; exact Fin.val_injective.ne hne
      have hm := (meet_iff ..).mpr ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩
      simpa [compatible, hl, heq, hm] using hc _ a _ b
    · rw [b] at h₂
      have := (hf _ a).2.2
      dsimp only at h₂
      omega
    · rw [a] at h₁
      have := (hf _ b).2.2
      dsimp only at h₁
      omega
    · rw [a] at h₁
      rw [b] at h₂
      dsimp only at h₁ h₂
      omega

-- Greedily color a layout. The last vertex needs to avoid at most k earlier slots.
private theorem slots {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n) (small : ∀ j, (G.layoutFrontier e j).card ≤ k) (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin (k + 1), ∀ x ∈ S, ∀ y ∈ S, x ∈ G.layoutFrontier e (e y) → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨v, hv, last⟩ := exists_max_image S e ne
    obtain ⟨c, hc⟩ := ih _ (erase_ssubset hv)
    have hlt : ((G.layoutFrontier e (e v)).image c).card < (univ : Finset (Fin (k + 1))).card := by
      rw [card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (small _))
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun x => if x = v then a else c x, fun x hx y hy hxy => ?_⟩
    have earlier : e x < e y := by
      simp only [SimpleGraph.layoutFrontier, mem_filter] at hxy
      exact hxy.2.1
    have hne : x ≠ v := fun heq => (earlier.trans_le (last _ hy)).ne (congrArg e heq)
    simp only [hne, ↓reduceIte]
    split
    · subst y
      exact fun h => ha (mem_image.mpr ⟨x, hxy, h⟩)
    · exact hc x (mem_erase.mpr ⟨hne, hx⟩) y (mem_erase.mpr ⟨by assumption, hy⟩) hxy

private theorem complete {i : PathwidthChordalGraphsInstance} (hw : WellFormed i)
    (hf : PathwidthChordalGraphsFeasible i) :
    ∃ rs, check i rs = true ∧ rs.length = 2 * i.2.1.length ∧ ∀ r ∈ rs, r.1 < i.1 := by
  classical
  have layout := SimpleGraph.hasPathwidthAtMost_iff_layout.mp
    (show (Graph i).HasPathwidthAtMost i.2.2 from hf)
  rw [Fintype.card_fin] at layout
  obtain ⟨e, small⟩ := layout
  obtain ⟨c, hc⟩ := slots e small univ
  -- The last point of an interval is the latest position in the closed neighborhood.
  have latest (v : Fin i.1) : ∃ w, (w = v ∨ (Graph i).Adj v w) ∧
      ∀ z, z = v ∨ (Graph i).Adj v z → e z ≤ e w := by
    let S := univ.filter fun z => z = v ∨ (Graph i).Adj v z
    have mem (z) : z ∈ S ↔ z = v ∨ (Graph i).Adj v z := by simp [S]
    obtain ⟨w, hw, hm⟩ := exists_max_image S e ⟨v, (mem _).mpr (.inl rfl)⟩
    exact ⟨w, (mem _).mp hw, fun z hz => hm _ ((mem _).mpr hz)⟩
  choose last near hlast using latest
  let mk (v : Fin i.1) : Row := (v.val, (c v).val, (e v).val, (e (last v)).val)
  have earlier (x y) (h : e x < e y) (h' : e y ≤ e (last x)) : c x ≠ c y := by
    apply hc x (mem_univ _) y (mem_univ _)
    simp only [SimpleGraph.layoutFrontier, mem_filter]
    refine ⟨mem_univ _, h, last x, ?_, h'⟩
    exact (near x).resolve_left fun heq => (h.trans_le h').ne (congrArg e heq.symm)
  have compat (x y) : compatible (mk x) (mk y) = true := by
    by_cases h : x = y
    · simp [compatible, h]
    have hne := Fin.val_injective.ne h
    simp only [compatible, mk, hne, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, meet_iff]
    rintro ⟨heq, a, b⟩
    rcases lt_or_gt_of_ne (e.injective.ne h) with lt | gt
    · exact earlier x y lt b (Fin.ext heq)
    · exact earlier y x gt a (Fin.ext heq.symm)
  let left (a : {a // a ∈ i.2.1}) : Fin i.1 := ⟨a.val.1, (hw.1.2 _ a.property).1⟩
  let right (a : {a // a ∈ i.2.1}) : Fin i.1 := ⟨a.val.2, (hw.1.2 _ a.property).2.1⟩
  let vs := i.2.1.attach.map left ++ i.2.1.attach.map right
  refine ⟨vs.map mk, ?_, by simp [vs, two_mul], ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map, fits_iff,
      List.any_eq_true, covers, decide_eq_true_eq, meet_iff]
    refine ⟨⟨fun v _ => ⟨Nat.le_of_lt_succ (c v).isLt, hlast v v (.inl rfl), (e (last v)).isLt⟩,
      fun x _ y _ => compat x y⟩, fun a ha => ?_⟩
    let p : {a // a ∈ i.2.1} := ⟨a, ha⟩
    have hadj : (Graph i).Adj (left p) (right p) :=
      ⟨fun h => (hw.1.2 _ ha).2.2.1 (congrArg Fin.val h), .inl ha⟩
    have hp := List.mem_attach i.2.1 p
    refine ⟨mk (left p), List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hp)),
      mk (right p), List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hp)),
      ⟨rfl, rfl⟩, hlast _ _ (.inr hadj.symm), hlast _ _ (.inr hadj)⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact v.isLt

/-! ### Reading the intervals from framed bit strings -/

private def edge (s : Bits) : Edge := (decodeNat (firstFrame s), decodeNat (afterFrame s))

private theorem edge_eq {s : Bits} {e : Edge} (h : bitDecode s = some e) : edge s = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private def readRow (s : Bits) : Row :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    edge (afterFrame (afterFrame s)))

private theorem readRow_eq {s : Bits} {r : Row} (h : bitDecode s = some r) : readRow s = r := by
  obtain ⟨hv, ht⟩ := decode_pair_fields h
  obtain ⟨hc, hi⟩ := decode_pair_fields ht
  exact Prod.ext (Option.some.inj hv) (Prod.ext (Option.some.inj hc) (edge_eq hi))

-- Pass the edge and the first candidate row to the inner search for a second row.
private def secondRow (p s : Bits) : Bool :=
  covers (edge (firstFrame p)) (readRow (afterFrame p)) (readRow s)

private def firstRow (p r : Bits) : Bool :=
  anyF secondRow (delimit (firstFrame p) ++ r) (afterFrame p)

private def covered (w e : Bits) : Bool := anyF firstRow (delimit e ++ w) w

private theorem covered_eq {w e : Bits} {rs : List Row} {a : Edge}
    (hw : bitDecode w = some rs) (he : bitDecode e = some a) :
    covered w e = rs.any fun r => rs.any (covers a r) := by
  apply anyF_decode hw
  intro r u hr
  simp only [firstRow, firstFrame_delimit, afterFrame_delimit]
  apply anyF_decode hw
  intro s v hs
  simp only [secondRow, firstFrame_delimit, afterFrame_delimit, edge_eq he, readRow_eq hr,
    readRow_eq hs]

private def checkRaw (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  allF (fun p r => fits (decodeNat (firstFrame p)) (decodeNat (afterFrame p)) (readRow r))
    (delimit n ++ k) w &&
    allF (fun l a => allF (fun b c => compatible (readRow b) (readRow c)) a l) w w &&
    allF covered w es

private theorem checkRaw_eq {x w : Bits} {i : PathwidthChordalGraphsInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : checkRaw x w = check i rs := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  unfold checkRaw check
  dsimp only
  congr 1
  · congr 1
    · apply allF_decode hw
      intro r a hr
      simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj hn, Option.some.inj hk,
        readRow_eq hr]
    · apply allF_decode hw
      intro r a hr
      apply allF_decode hw
      intro s b hs
      rw [readRow_eq hr, readRow_eq hs]
  · exact allF_decode he fun _ _ ha => covered_eq hw ha

private def verify (q : Bits × Bits) : Bool :=
  let es := firstFrame (afterFrame q.1)
  (bitDecode (α := PathwidthChordalGraphsInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    gcCheck (gcInst (firstFrame q.1) es) es &&
    decide (0 < decodeNat (afterFrame (afterFrame q.1))) && checkRaw q.1 q.2

open GraphColoring.Verification in
private theorem verify_iff {x w : Bits} {i : PathwidthChordalGraphsInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ WellFormed i ∧ check i rs = true := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  -- With the edge list itself as the colours, the colouring test checks exactly simplicity.
  have hg : ok i.1 i.1 i.2.1 i.2.1 = true ↔ GraphColoring.WellFormed i := by
    refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
    simp only [ok, recs, List.zipWith_self, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne, List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff,
      List.pairwise_map, true_and]
    refine ⟨⟨em _, fun e he => ?_⟩, h.1.imp_of_mem ?_⟩
    · obtain ⟨a, b, c, -⟩ := h.2 e he
      exact ⟨a, b, a, b, c, c⟩
    · intro a b ha hb hab
      rw [pairOk_iff]
      have rev := (h.2 a ha).2.2.2
      refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
      have swap : (a.2, a.1) = b := Prod.ext h.2 h.1
      exact rev (swap.symm ▸ hb)
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    gcCheck_eq hn he he, hg, Option.some.inj hk, decide_eq_true_eq, checkRaw_eq hx hw]
  rfl

/-! ### Polynomial time -/

private theorem polyMeet {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => meet (edge (a s)) (edge (b s)) :=
  combine Bool.and (polyNotB (polyNatLt (hb.comp polyAfterFrame) (ha.comp polyFirstFrame)))
    (polyNotB (polyNatLt (ha.comp polyAfterFrame) (hb.comp polyFirstFrame)))

private theorem polyCovered : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have e := f.comp f
  have r := f.comp a
  have interval := a.comp a
  have h : IsPolyTime fun s => secondRow (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (r.comp f) (e.comp f))
      (polyNatEq (a.comp f) (e.comp a))) (polyMeet (r.comp interval) (a.comp interval))
  exact polyAnyF (P := firstRow) (polyAnyF (P := secondRow) h (polyPack e a) r) (polyPack a f) f

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have slot := a.comp f
  have interval := a.comp a
  have u := f.comp interval
  have v := a.comp interval
  have hc : IsPolyTime fun s => compatible (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    polyIteB (polyNatEq (f.comp f) (a.comp f)) (combine Bool.and
      (polyNatEq (u.comp f) (v.comp f)) (polyNatEq (u.comp a) (v.comp a)))
      (polyNotB (combine Bool.and (polyNatEq (f.comp slot) (a.comp slot)) (polyMeet u v)))
  unfold checkRaw
  refine combine Bool.and (combine Bool.and ?_ ?_) (polyAllF (P := covered) polyCovered hw
    (hx.comp slot))
  · apply polyAllF _ (polyPack (hx.comp f) (hx.comp interval)) hw
    exact combine Bool.and (combine Bool.and (polyNotB (polyNatLt (f.comp a) (a.comp slot)))
      (polyNotB (polyNatLt (v.comp a) (v.comp f)))) (polyNatLt (v.comp a) (f.comp f))
  · apply polyAllF _ hw hw
    exact polyAllF (P := fun b c => compatible (readRow b) (readRow c)) hc a f

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have a := x.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable PathwidthChordalGraphsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair)
      polyDecodable_nat)
  have cert : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat pair))
  have n := x.comp polyFirstFrame
  have es := a.comp polyFirstFrame
  have hg := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (n.comp StreamScan.polyDelimit) (es.comp StreamScan.polyDelimit)) n)
    es).comp isPolyTime_gcCheck
  have hk := polyNatLt (polyConst []) (a.comp polyAfterFrame)
  have raw := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (inst _ x) (cert _ w)) hg) hk) (polyCheck x w)
  refine polyFromRaw raw fun ⟨b, c⟩ => ?_
  rw [show bitEncode (b, c) = delimit (bitEncode b) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  rfl

/-! ### Certificate length and membership -/

private theorem short {x : Bits} {i : PathwidthChordalGraphsInstance} (hx : bitDecode x = some i)
    {rs : List Row} (hc : check i rs = true) (hl : rs.length = 2 * i.2.1.length)
    (hb : ∀ r ∈ rs, r.1 < i.1) :
    (bitEncode rs).length ≤ (Polynomial.C 42 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  have sn := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
  have sk := MinimumEquivalentDigraph.size_decodeNat_le (afterFrame (afterFrame x))
  rw [Option.some.inj hn] at sn
  rw [Option.some.inj (decode_pair_fields ht).2] at sk
  have hs := length_frames x
  have ht' := length_afterFrame_le (afterFrame x)
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  have hf := hc.1.1
  refine (MinimumEquivalentDigraph.length_encode_list_le rs (7 * (x.length + 1) + 3) ?_).trans ?_
  · intro r hr
    obtain ⟨a, b, c⟩ := (fits_iff ..).mp (hf _ hr)
    have := (Nat.size_le_size (hb _ hr).le).trans sn
    have := (Nat.size_le_size a).trans sk
    have := (Nat.size_le_size (b.trans c.le)).trans sn
    have := (Nat.size_le_size c.le).trans sn
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    rw [List.length_append, List.length_append, length_delimit, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · have hlen : rs.length ≤ 2 * x.length := hl.trans_le
      (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
    apply (Nat.mul_le_mul_right _ hlen).trans
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

/-- **PATHWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem pathwidth_mem_NP :
    pathwidthDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 42 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp [pathwidthDec, hx, verify]
  | some i =>
    simp only [pathwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hc, hl, hb⟩ := complete hw hf
      exact ⟨bitEncode rs, short hx hc hl hb, (verify_iff hx (bitDecode_bitEncode rs)).mpr ⟨hw, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hr : bitDecode (α := List Row) w with
      | none => simp [verify, hr] at hv
      | some rs =>
        obtain ⟨hw, hc⟩ := (verify_iff hx hr).mp hv
        exact ⟨hw, sound hc⟩

end MetaMathlibExt.Complexity.NPComplete.Pathwidth
