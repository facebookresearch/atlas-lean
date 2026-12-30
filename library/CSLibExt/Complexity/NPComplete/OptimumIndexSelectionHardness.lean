/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimumIndexSelectionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Tauto

/-!
# 3SAT reduces to OPTIMUM INDEX SELECTION

The reduction goes via VERTEX COVER, using two distinguished attributes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan

private abbrev Edge := ℕ × ℕ
private abbrev Word := List Bool

private def edgeBit (e : Edge) (j : ℕ) : Bool := decide (j = e.1 ∨ j = e.2)

private def record (n a b : ℕ) (f : ℕ → Bool) : List ℕ :=
  a :: b :: (List.range n).map (fun j => (f j).toNat)

private def anchors (n : ℕ) : List (List ℕ) :=
  [record n 0 0 (fun _ => false), record n 1 0 (fun _ => false), record n 0 1 (fun _ => false)]

private def edgeRecords (n i : ℕ) (e : Edge) : List (List ℕ) :=
  [record n (i + 2) 0 (fun _ => false), record n (i + 2) 0 (edgeBit e)]

private def records (n : ℕ) (es : List Edge) : List (List ℕ) :=
  anchors n ++ es.zipIdx.flatMap (fun (e, i) => edgeRecords n i e)

private def instanceOf (n k : ℕ) (es : List Edge) : OptimumIndexSelectionInstance :=
  (n + 2, records n es, k + 2)

private def Separates {n : ℕ} (I : Finset (Fin (n + 2))) (r s : List ℕ) : Prop :=
  ∃ a ∈ I, r.getD a.val 0 ≠ s.getD a.val 0

private theorem indexing_iff_pairwise (i : OptimumIndexSelectionInstance) (I : Finset (Fin i.1)) :
    IsIndexingSet i I ↔ i.2.1.Pairwise (fun r s => ∃ a ∈ I, r.getD a.val 0 ≠ s.getD a.val 0) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b ha hb hab
    exact h ⟨a, ha⟩ ⟨b, hb⟩ (fun he => hab.ne (congrArg Fin.val he))
  · intro h a b hab
    have hv : a.val ≠ b.val := fun he => hab (Fin.ext he)
    rcases lt_or_gt_of_ne hv with hl | hl
    · exact h a.val b.val a.isLt b.isLt hl
    · obtain ⟨j, hj, hd⟩ := h b.val a.val b.isLt a.isLt hl
      exact ⟨j, hj, Ne.symm hd⟩

private def vertexColumn (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  (Fin.succEmb n).trans (Fin.succEmb (n + 1))

private theorem record_vertex (n a b : ℕ) (f : ℕ → Bool) (j : Fin n) :
    (record n a b f).getD (vertexColumn n j).val 0 = (f j).toNat := by
  change ((List.range n).map (fun j => (f j).toNat)).getD j.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

private theorem separates_record {n a b c d : ℕ} {I : Finset (Fin (n + 2))} {f g : ℕ → Bool} :
    Separates I (record n a b f) (record n c d g) ↔
      (0 ∈ I ∧ a ≠ c) ∨ (1 ∈ I ∧ b ≠ d) ∨
        ∃ j : Fin n, vertexColumn n j ∈ I ∧ f j ≠ g j := by
  have h (j : Fin n) : (f j).toNat ≠ (g j).toNat ↔ f j ≠ g j := by
    cases f j <;> cases g j <;> decide
  constructor
  · rintro ⟨j, hj, hd⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun v => ?_) j) j hj hd
    · exact fun hm hn => Or.inl ⟨hm, hn⟩
    · exact fun hm hn => Or.inr (Or.inl ⟨hm, hn⟩)
    · intro hm hn
      change vertexColumn n v ∈ I at hm
      change (record n a b f).getD (vertexColumn n v).val 0 ≠
        (record n c d g).getD (vertexColumn n v).val 0 at hn
      exact Or.inr (Or.inr ⟨v, hm, (h v).mp (by simpa only [record_vertex] using hn)⟩)
  · rintro (⟨hj, hd⟩ | ⟨hj, hd⟩ | ⟨j, hj, hd⟩)
    · exact ⟨0, hj, hd⟩
    · exact ⟨1, hj, hd⟩
    · exact ⟨vertexColumn n j, hj, by simpa only [record_vertex] using (h j).mpr hd⟩

private def picked {n : ℕ} (I : Finset (Fin (n + 2))) : Finset (Fin n) :=
  Finset.univ.filter (fun j => vertexColumn n j ∈ I)

private theorem mem_picked {n : ℕ} {I : Finset (Fin (n + 2))} {j : Fin n} :
    j ∈ picked I ↔ vertexColumn n j ∈ I := by simp [picked]

private def Meets {n : ℕ} (s : Finset (Fin n)) (e : Edge) : Prop :=
  ∃ j ∈ s, j.val = e.1 ∨ j.val = e.2

private theorem anchors_separated {n : ℕ} (I : Finset (Fin (n + 2))) :
    (anchors n).Pairwise (Separates I) ↔ 0 ∈ I ∧ 1 ∈ I := by
  simp [anchors, List.pairwise_cons, separates_record]
  tauto

private theorem edgeRecords_separated {n : ℕ} (I : Finset (Fin (n + 2))) (i : ℕ) (e : Edge) :
    (edgeRecords n i e).Pairwise (Separates I) ↔ Meets (picked I) e := by
  have h (j : Fin n) : (¬ j.val = e.1 → j.val = e.2) ↔ j.val = e.1 ∨ j.val = e.2 := by
    tauto
  simp [edgeRecords, List.pairwise_cons, separates_record, Meets, mem_picked, edgeBit, h]

private theorem anchor_tag {n : ℕ} {r : List ℕ} (hr : r ∈ anchors n) : r.getD 0 0 < 2 := by
  simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [record]

private theorem edge_tag {n i : ℕ} {e : Edge} {r : List ℕ} (hr : r ∈ edgeRecords n i e) :
    r.getD 0 0 = i + 2 := by
  simp only [edgeRecords, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

private theorem records_separated {n : ℕ} (I : Finset (Fin (n + 2))) (es : List Edge) :
    (records n es).Pairwise (Separates I) ↔
      0 ∈ I ∧ 1 ∈ I ∧ ∀ e ∈ es, Meets (picked I) e := by
  rw [records, List.pairwise_append, List.pairwise_flatMap, anchors_separated]
  have hm : (∀ p ∈ es.zipIdx, (edgeRecords n p.2 p.1).Pairwise (Separates I)) ↔
      ∀ e ∈ es, Meets (picked I) e := by
    simp only [edgeRecords_separated, List.forall_mem_iff_getElem, List.length_zipIdx,
      List.getElem_zipIdx]
  rw [hm]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h, _⟩, _⟩
    exact ⟨h0, h1, h⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, h1⟩, ⟨h, ?_⟩, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij r hr s hs
      refine ⟨0, h0, ?_⟩
      change r.getD 0 0 ≠ s.getD 0 0
      rw [edge_tag hr, edge_tag hs]
      change es.zipIdx[i].2 + 2 ≠ es.zipIdx[j].2 + 2
      simp only [List.getElem_zipIdx, Nat.zero_add]
      exact Nat.ne_of_lt (Nat.add_lt_add_right hij 2)
    · intro r hr s hs
      obtain ⟨⟨e, i⟩, _, hi⟩ := List.mem_flatMap.mp hs
      have htag := anchor_tag hr
      refine ⟨0, h0, ?_⟩
      change r.getD 0 0 ≠ s.getD 0 0
      rw [edge_tag hi]
      omega

private theorem instanceOf_wellFormed (n k : ℕ) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < n) : WellFormed (instanceOf n k es) := by
  constructor
  · change ∀ r ∈ records n es, r.length = n + 2
    intro r hr
    simp only [records, List.mem_append, anchors, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, edgeRecords] at hr
    rcases hr with (rfl | rfl | rfl) | ⟨i, _, rfl | rfl⟩ <;> simp [record]
  · have hp := (records_separated (n := n) Finset.univ es).mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, fun e h =>
        ⟨⟨e.1, he e h⟩, mem_picked.mpr (Finset.mem_univ _), Or.inl rfl⟩⟩
    exact hp.imp (fun ⟨a, _, hn⟩ heq => hn (congrArg (fun r : List ℕ => r.getD a.val 0) heq))

private def withAnchors {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert 0 (insert 1 (s.map (vertexColumn n)))

private theorem vertexColumn_ne_zero {n : ℕ} (j : Fin n) : vertexColumn n j ≠ 0 := by
  intro h
  have h' : j.val + 1 + 1 = 0 := congrArg Fin.val h
  omega

private theorem vertexColumn_ne_one {n : ℕ} (j : Fin n) : vertexColumn n j ≠ 1 := by
  intro h
  have h' : j.val + 1 + 1 = 1 := congrArg Fin.val h
  omega

private theorem picked_withAnchors {n : ℕ} (s : Finset (Fin n)) : picked (withAnchors s) = s := by
  ext j
  simp [mem_picked, withAnchors, vertexColumn_ne_zero, vertexColumn_ne_one]

private theorem card_withAnchors {n : ℕ} (s : Finset (Fin n)) :
    (withAnchors s).card = s.card + 2 := by
  have h0 : (0 : Fin (n + 2)) ∉ insert 1 (s.map (vertexColumn n)) := by
    simp [Finset.mem_map, vertexColumn_ne_zero, show (0 : Fin (n + 2)) ≠ 1 from by
      intro h; have h' : 0 = 1 := congrArg Fin.val h; omega]
  have h1 : (1 : Fin (n + 2)) ∉ s.map (vertexColumn n) := by
    simp [Finset.mem_map, vertexColumn_ne_one]
  simp only [withAnchors, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
    Finset.card_map, Nat.add_assoc]

private theorem feasible_iff (n k : ℕ) (es : List Edge) :
    OptimumIndexSelectionFeasible (instanceOf n k es) ↔
      ∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ e ∈ es, Meets s e := by
  constructor
  · rintro ⟨I, hI, hc⟩
    have hp : (records n es).Pairwise (Separates I) := (indexing_iff_pairwise _ _).mp hI
    obtain ⟨h0, h1, h⟩ := (records_separated I es).mp hp
    have hsub : withAnchors (picked I) ⊆ I := by
      intro j hj
      simp only [withAnchors, Finset.mem_insert, Finset.mem_map] at hj
      rcases hj with rfl | rfl | ⟨v, hv, rfl⟩
      · exact h0
      · exact h1
      · exact mem_picked.mp hv
    have hle := Finset.card_le_card hsub
    rw [card_withAnchors] at hle
    change I.card ≤ k + 2 at hc
    exact ⟨picked I, Nat.le_of_add_le_add_right (hle.trans hc), h⟩
  · rintro ⟨s, hc, h⟩
    refine ⟨withAnchors s, (indexing_iff_pairwise _ _).mpr ?_, ?_⟩
    · apply (records_separated (withAnchors s) es).mpr
      exact ⟨by simp [withAnchors], by simp [withAnchors], by simpa only [picked_withAnchors]⟩
    · change (withAnchors s).card ≤ k + 2
      rw [card_withAnchors]
      omega

private theorem meets_edges_iff {n : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (s : Finset (Fin n)) :
    (∀ e ∈ edgesOfBits n bits, Meets s e) ↔ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · intro h
    have hit (a b : Fin n) (hab : a.val < b.val) (hadj : (toGraph n bits).Adj a b) :
        a ∈ s ∨ b ∈ s := by
      obtain ⟨j, hj, he⟩ := h _ ((mem_edges hb hab b.isLt).mpr hadj.2)
      rcases he with he | he
      · exact Or.inl (Fin.ext he ▸ hj)
      · exact Or.inr (Fin.ext he ▸ hj)
    intro a b hadj
    rcases lt_or_gt_of_ne (fun h => hadj.ne (Fin.ext h)) with hlt | hlt
    · exact hit a b hlt hadj
    · exact (hit b a hlt hadj.symm).symm
  · intro h e he
    obtain ⟨hab, hb'⟩ := edge_increasing he
    let a : Fin n := ⟨e.1, hab.trans hb'⟩
    let b : Fin n := ⟨e.2, hb'⟩
    have hadj : (toGraph n bits).Adj a b :=
      ⟨fun hv => hab.ne (congrArg Fin.val hv), (mem_edges hb hab hb').mp he⟩
    rcases h hadj with ha | hb
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨b, hb, Or.inr rfl⟩

private theorem feasible_iff_exact_cover {n k : ℕ} {bits : Word}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    OptimumIndexSelectionFeasible (instanceOf n k (edgesOfBits n bits)) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  rw [feasible_iff]
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    refine ⟨t, ht, (meets_edges_iff hb t).mp ?_⟩
    intro e he
    obtain ⟨j, hj, he'⟩ := hc e he
    exact ⟨j, hst hj, he'⟩
  · rintro ⟨s, hs, hc⟩
    exact ⟨s, hs.le, (meets_edges_iff hb s).mpr hc⟩

/-! ### Polynomial-time construction -/

private theorem rawRecord {α : Type} [BitstringEncoding α] {ns : α → Word}
    {a b : α → ℕ} {f : α → ℕ → Bool} (hn : PolyRaw ns) (ha : PolyRaw a) (hb : PolyRaw b)
    (hf : PolyRaw (fun p : α × ℕ => f p.1 p.2)) :
    PolyRaw (fun x => record (ns x).length (a x) (b x) (f x)) := by
  have hd := (PolyRaw.ite hf (PolyRaw.const (1 : ℕ)) (PolyRaw.const (0 : ℕ))).congr
    (g := fun p : α × ℕ => (f p.1 p.2).toNat) (fun p => by cases f p.1 p.2 <;> rfl)
  exact PolyRaw.cons ha (PolyRaw.cons hb (PolyRaw.listMap (hn.comp PolyRaw.rangeLength) hd))

private theorem rawEdgeBit : PolyRaw (fun p : Edge × ℕ => edgeBit p.1 p.2) := by
  have h₁ : PolyRaw (fun p : Edge × ℕ => (p.2, p.1.1)) :=
    PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)
  have h₂ : PolyRaw (fun p : Edge × ℕ => (p.2, p.1.2)) :=
    PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)
  exact (PolyRaw.boolOp Bool.or (h₁.comp PolyRaw.natEq) (h₂.comp PolyRaw.natEq)).congr
    (fun p => Bool.eq_iff_iff.mpr (by simp [edgeBit]))

private theorem rawAnchors : PolyRaw (fun ns : Word => anchors ns.length) := by
  have h (a b : ℕ) : PolyRaw (fun ns : Word => record ns.length a b (fun _ => false)) :=
    rawRecord PolyRaw.id (PolyRaw.const a) (PolyRaw.const b) (PolyRaw.const false)
  exact PolyRaw.cons (h 0 0) (PolyRaw.cons (h 1 0) (PolyRaw.singleton (h 0 1)))

private theorem rawEdgeRecords :
    PolyRaw (fun p : (Word × List Edge) × (Edge × ℕ) =>
      edgeRecords p.1.1.length p.2.2 p.2.1) := by
  have hn : PolyRaw (fun p : (Word × List Edge) × (Edge × ℕ) => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have hi : PolyRaw (fun p : (Word × List Edge) × (Edge × ℕ) => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have ha := (hi.comp PolyRaw.succ).comp PolyRaw.succ
  have he : PolyRaw (fun p : ((Word × List Edge) × (Edge × ℕ)) × ℕ => (p.1.2.1, p.2)) :=
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst).pair PolyRaw.snd
  exact PolyRaw.cons (rawRecord hn ha (PolyRaw.const 0) (PolyRaw.const false))
    (PolyRaw.singleton (rawRecord hn ha (PolyRaw.const 0) (he.comp rawEdgeBit)))

private abbrev CoverData := Word × Word × List Edge

private def target (p : CoverData) : OptimumIndexSelectionInstance :=
  instanceOf p.1.length p.2.1.length p.2.2

private theorem rawTarget : PolyRaw target := by
  have hr : PolyRaw (fun p : Word × List Edge => records p.1.length p.2) :=
    (PolyRaw.fst.comp rawAnchors).append (PolyRaw.listFlatMapIdx PolyRaw.snd rawEdgeRecords)
  have hn : PolyRaw (fun p : CoverData => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hk : PolyRaw (fun p : CoverData => p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have he : PolyRaw (fun p : CoverData => (p.1, p.2.2)) :=
    PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.snd)
  exact ((hn.comp PolyRaw.succ).comp PolyRaw.succ).pair
    ((he.comp hr).pair ((hk.comp PolyRaw.succ).comp PolyRaw.succ))

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyLengthLe)

-- A defensive fallback for malformed data: the sole record has the wrong width.
private def malformedTarget : OptimumIndexSelectionInstance := (0, [[0]], 0)

private def convertData (s : Word) : Word :=
  bitEncode ((bitDecode (α := CoverData) s).elim malformedTarget target)

private theorem polyConvertData : IsPolyTime convertData := by
  have hn := polyCanonical_list polyCanonical_bool
  have he := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list polyDecodable_bool
  have hde := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  exact (PolyRaw.decodeElim (polyCanonical_prod hn (polyCanonical_prod hn he))
    (polyDecodable_prod hd (polyDecodable_prod hd hde)) rawTarget malformedTarget).comp polyEncode

-- The scan copies only the selected unary field of a Karp graph encoding.
private def countStep (second : Bool) : Option Bool → Bool → Option Bool × Word
  | some field, true => (some field, if field = second then [true] else [])
  | some false, false => (some true, [])
  | some true, false => (none, [])
  | none, _ => (none, [])

private def unaryCount (second : Bool) : Word → Word := scan (countStep second) (fun _ => [])
  (some false)

private theorem unaryCount_encodeKG (second : Bool) (k n : ℕ) (bits : Word) :
    unaryCount second (encodeKG k n bits) = List.replicate (if second then n else k) true := by
  have stopped (w : Word) : scan (countStep second) (fun _ => []) none w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [scan, countStep, List.nil_append, ih]
  have run (field : Bool) (m : ℕ) (w : Word) :
      scan (countStep second) (fun _ => []) (some field) (List.replicate m true ++ w) =
        (if field = second then List.replicate m true else []) ++
          scan (countStep second) (fun _ => []) (some field) w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, scan, countStep, ih]
      split_ifs <;> rfl
  cases second <;> simp [unaryCount, encodeKG, run, scan, countStep, stopped]

private def reduceVC (x : Word) : Word :=
  let y := cliqueToDensest x
  let ks := unaryCount false x
  let ns := unaryCount true x
  if y.isEmpty then [] else if decide (ks.length ≤ ns.length) then
    convertData (delimit (bitEncode ns) ++
      (delimit (bitEncode ks) ++ firstFrame (afterFrame y))) else []

private theorem polyReduceVC : IsPolyTime reduceVC := by
  have hc (b : Bool) : IsPolyTime (unaryCount b) := polyScan _ _ _
  have hy := isPolyTime_cliqueToDensest
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hp := polyPack ((hc true).comp polyEncode) (polyPack ((hc false).comp polyEncode) he)
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair (hc true) (hc false)).comp polyLengthLe)
      (hp.comp polyConvertData) (polyConst []))

private theorem reduceVC_encodeKG (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    reduceVC (encodeKG k n bits) =
      if k ≤ n then bitEncode (instanceOf n k (edgesOfBits n bits)) else [] := by
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (bitEncode n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2)) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases (bitEncode n) <;> rfl
  have hdata : firstFrame (afterFrame (cliqueToDensest (encodeKG k n bits))) =
      bitEncode (edgesOfBits n bits) := by
    rw [hy, afterFrame_delimit, firstFrame_delimit]
  simp only [reduceVC, hne, Bool.false_eq_true, ↓reduceIte, hdata, unaryCount_encodeKG,
    List.length_replicate, decide_eq_true_eq]
  congr 1
  change convertData (bitEncode ((List.replicate n true, List.replicate k true,
    edgesOfBits n bits) : CoverData)) = _
  simp [convertData, target, bitDecode_bitEncode]

private theorem reduceVC_correct (x : Word) :
    vertexCoverDec x = optimumIndexSelectionDec (reduceVC x) := by
  classical
  have hno : optimumIndexSelectionDec [] = false := rfl
  have bad (h : cliqueToDensest x = []) : optimumIndexSelectionDec (reduceVC x) = false := by
    rw [show reduceVC x = [] by simp [reduceVC, h], hno]
  cases hx : decodeKG x with
  | none =>
    rw [bad (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · rw [and_iff_right hb, reduceVC_encodeKG k n bits hb]
      by_cases hk : k ≤ n
      · rw [ite_eq_left hk, optimumIndexSelectionDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right (instanceOf_wellFormed n k _ (fun e h =>
            (edge_increasing h).1.trans (edge_increasing h).2))]
        exact (feasible_iff_exact_cover hb hk).symm
      · rw [ite_eq_right hk, hno]
        refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨s, hs, _⟩
        exact hk (by
          simpa only [hs, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ s)
    · rw [bad (by simp [cliqueToDensest, decodeKG_encodeKG, hb])]
      simp [hb]

/-- **3SAT reduces to OPTIMUM INDEX SELECTION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Comer (1978), Section 2 and Theorem 1. -/
public theorem sat3Dec_polyManyOneRed_optimumIndexSelection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec optimumIndexSelectionDec :=
  (vertexCoverDec_npHard sat3Dec sat3Dec_npComplete.1).trans
    ⟨reduceVC, polyReduceVC, reduceVC_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OptimumIndexSelection
