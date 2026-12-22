/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultiCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.List.Forall2

/-!
# MULTI-CUT belongs to NP

A certificate gives a family of vertex lists, a total and one payment per edge. Each demand
must have a list containing its source but not its terminal. Each edge must either preserve
membership in every list or be paid for at its full weight. Deleting the latter edges therefore
separates every demand. The payments and their total form a SUBSET SUM instance with every
number selected.

The vertex count can be exponential in the input length. For each demand it suffices to list
the reachable vertices among its source and the endpoints of the input edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Certificate := List (List ℕ) × ℕ × List ℕ

private def Safe (S : List (List ℕ)) (e : Edge) : Prop :=
  ∀ L ∈ S, e.1 ∈ L ↔ e.2.1 ∈ L

private def Valid (i : MultiCutInstance) (c : Certificate) : Prop :=
  (∀ p ∈ i.2.2.1, ∃ L ∈ c.1, p.1 ∈ L ∧ p.2 ∉ L) ∧
  List.Forall₂ (fun e b => Safe c.1 e ∨ e.2.2 = b) i.2.1 c.2.2 ∧ c.2.1 ≤ i.2.2.2

private theorem adj_iff {i : MultiCutInstance} {E : List Edge} {u v : Fin i.1} :
    (Graph i E).Adj u v ↔ u ≠ v ∧ ((∃ e ∈ E, e.1 = u.val ∧ e.2.1 = v.val) ∨
      ∃ e ∈ E, e.1 = v.val ∧ e.2.1 = u.val) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq]

/-- Retain unpaid edges only when their ends agree on every side. -/
private theorem extract_cut {S : List (List ℕ)} {E : List Edge} {B : List ℕ}
    (h : List.Forall₂ (fun e b => Safe S e ∨ e.2.2 = b) E B) :
    ∃ C : List Edge, C.Sublist E ∧ (C.map fun e => e.2.2).sum ≤ B.sum ∧
      ∀ e ∈ E, e ∉ C → Safe S e := by
  induction h with
  | nil => exact ⟨[], .refl _, le_rfl, by simp⟩
  | @cons e b E B he _ ih =>
    obtain ⟨C, hc, hs, hsafe⟩ := ih
    rcases he with h | rfl
    · refine ⟨C, hc.cons e, by simp only [List.sum_cons]; omega, fun f hf hn => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h
      · exact hsafe f hf hn
    · refine ⟨e :: C, hc.cons_cons e, by simpa using hs, fun f hf hn => ?_⟩
      simp only [List.mem_cons, not_or] at hn
      exact hsafe f ((List.mem_cons.mp hf).resolve_left hn.1) hn.2

private theorem sound {i : MultiCutInstance} {c : Certificate} (h : Valid i c)
    (hsum : c.2.2.sum = c.2.1) : MultiCutFeasible i := by
  obtain ⟨C, hc, hs, hsafe⟩ := extract_cut h.2.1
  refine ⟨C, hc, hs.trans (hsum.le.trans h.2.2), fun p hp hu hv hr => ?_⟩
  obtain ⟨L, hL, hsrc, htgt⟩ := h.1 p hp
  have step {u v : Fin i.1} (ha : ((Graph i i.2.1).deleteEdges (Graph i C).edgeSet).Adj u v) :
      u.val ∈ L ↔ v.val ∈ L := by
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, adj_iff, adj_iff] at ha
    obtain ⟨⟨hne, he⟩, hn⟩ := ha
    rcases he with ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩
    · have hn' : e ∉ C := fun hm => hn ⟨hne, .inl ⟨e, hm, h₁, h₂⟩⟩
      rw [← h₁, ← h₂]; exact hsafe e he hn' L hL
    · have hn' : e ∉ C := fun hm => hn ⟨hne, .inr ⟨e, hm, h₁, h₂⟩⟩
      rw [← h₁, ← h₂]; exact (hsafe e he hn' L hL).symm
  have closed {u v : Fin i.1}
      (r : ((Graph i i.2.1).deleteEdges (Graph i C).edgeSet).Reachable u v) :
      u.val ∈ L ↔ v.val ∈ L := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at r
    induction r with
    | refl => rfl
    | tail _ ha ih => exact ih.trans (step ha)
  exact htgt ((closed hr).mp hsrc)

private theorem complete {i : MultiCutInstance} (hw : WellFormed i) (hf : MultiCutFeasible i) :
    ∃ c : Certificate, Valid i c ∧ c.2.2.sum = c.2.1 ∧ c.1.length = i.2.2.1.length ∧
      ∀ L ∈ c.1, L.length ≤ 2 * i.2.1.length + 1 ∧ ∀ v ∈ L, v < i.1 := by
  classical
  obtain ⟨C, hc, hcost, hsep⟩ := hf
  let G := (Graph i i.2.1).deleteEdges (Graph i C).edgeSet
  let ends := i.2.1.map Prod.fst ++ i.2.1.map (fun e => e.2.1)
  let side (p : ℕ × ℕ) := (p.1 :: ends).filter fun v =>
    decide (∃ hs : p.1 < i.1, ∃ hv : v < i.1, G.Reachable ⟨p.1, hs⟩ ⟨v, hv⟩)
  let S := i.2.2.1.map side
  let pay (e : Edge) := if e ∈ C then e.2.2 else 0
  have hpay : (i.2.1.map pay).sum = (C.map fun e => e.2.2).sum := by
    have hfilter : (i.2.1.filter fun e => decide (e ∈ C)).toFinset = C.toFinset := by
      ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact and_iff_right_of_imp fun he => hc.subset he
    unfold pay
    rw [List.sum_map_ite (fun e => e ∈ C) (fun e => e.2.2) (fun _ => 0),
      ← List.sum_toFinset _ (hw.1.filter _), hfilter, List.sum_toFinset _ (hw.1.sublist hc)]
    simp
  refine ⟨(S, (i.2.1.map pay).sum, i.2.1.map pay), ⟨?_, ?_, hpay.le.trans hcost⟩, rfl,
    List.length_map side, ?_⟩
  · intro p hp
    have hs := (hw.2.2.2.1 p hp).1
    refine ⟨side p, List.mem_map_of_mem hp, List.mem_filter.mpr ⟨by simp,
      decide_eq_true ⟨hs, hs, .refl _⟩⟩, fun ht => ?_⟩
    obtain ⟨hu, hv, hr⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    exact hsep p hp hu hv hr
  · change List.Forall₂ _ _ (i.2.1.map pay)
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro e he
    by_cases hmem : e ∈ C
    · exact .inr (by simp [pay, hmem])
    left
    obtain ⟨hu, hv, hne⟩ := hw.2.1 e he
    have ha : G.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ := by
      unfold G
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, adj_iff, adj_iff]
      refine ⟨⟨Fin.ne_of_val_ne hne, .inl ⟨e, he, rfl, rfl⟩⟩, ?_⟩
      rintro ⟨-, h⟩
      have : ∃ f ∈ C, (f.1 = e.1 ∧ f.2.1 = e.2.1 ∨ f.1 = e.2.1 ∧ f.2.1 = e.1) := by
        rcases h with ⟨f, hf, h⟩ | ⟨f, hf, h⟩
        · exact ⟨f, hf, .inl h⟩
        · exact ⟨f, hf, .inr h⟩
      obtain ⟨f, hf, heq⟩ := this
      exact hmem ((hw.2.2.1 f (hc.subset hf) e he heq) ▸ hf)
    intro L hL
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hL
    have h₁ : e.1 ∈ p.1 :: ends := List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem he))
    have h₂ : e.2.1 ∈ p.1 :: ends := List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem he))
    simp only [side, List.mem_filter, h₁, h₂, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨hs, _, h⟩ => ⟨hs, hv, h.trans ha.reachable⟩,
      fun ⟨hs, _, h⟩ => ⟨hs, hu, h.trans ha.symm.reachable⟩⟩
  · intro L hL
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hL
    refine ⟨List.length_filter_le _ _ |>.trans ?_, fun v hv => ?_⟩
    · simp [ends, two_mul]
    · obtain ⟨_, h, _⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
      exact h

/-! ### Reading the frames -/

private abbrev Bits := List Bool

private def readEdge (r : Bits) : Edge :=
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (afterFrame (afterFrame r)))

private theorem readEdge_eq {r : Bits} {e : Edge} (hr : bitDecode r = some e) : readEdge r = e := by
  obtain ⟨hu, h⟩ := decode_pair_fields hr
  obtain ⟨hv, hw⟩ := decode_pair_fields h
  simp only [readEdge, Option.some.inj hu, Option.some.inj hv, Option.some.inj hw]

private def SameEnds (e f : Edge) : Prop :=
  (e.1 = f.1 ∧ e.2.1 = f.2.1) ∨ (e.1 = f.2.1 ∧ e.2.1 = f.1)

-- For equal unordered endpoints insist on identical *raw* frames. The count check then
-- rejects repetitions, including repetitions with different encodings of a number.
private def compatible (r s : Bits) : Bool :=
  let e := readEdge r
  let f := readEdge s
  !((decide (e.1 = f.1) && decide (e.2.1 = f.2.1)) ||
    (decide (e.1 = f.2.1) && decide (e.2.1 = f.1))) ||
    decide (decodeNat (r ++ [true]) = decodeNat (s ++ [true]))

private theorem compatible_iff (r s : Bits) :
    compatible r s = true ↔ (SameEnds (readEdge r) (readEdge s) → r = s) := by
  have he : decodeNat (r ++ [true]) = decodeNat (s ++ [true]) ↔ r = s := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    have h' := congrArg encodeNat h
    simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat] using h'
  simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, he, SameEnds, imp_iff_not_or]

private def uniqueRaw (E : Bits) : Bool :=
  FrameCount.countCheck false E [true, true] && allF (fun es r => allF compatible r es) E E

private theorem uniqueRaw_iff {E : Bits} {es : List Edge} (hE : bitDecode E = some es) :
    uniqueRaw E = true ↔ es.Nodup ∧ ∀ e ∈ es, ∀ f ∈ es, SameEnds e f → e = f := by
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hE
  have he : ps.map readEdge = es := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact List.Forall₂.imp (fun _ _ h => readEdge_eq h) (List.mapM_eq_some_iff_forall₂.mp hm)
  have hc : FrameCount.countCheck false E [true, true] = true ↔ ps.Nodup := by
    simp only [FrameCount.countCheck, hp, List.all_eq_true, List.length_cons, List.length_nil,
      beq_iff_eq, decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    have := List.count_pos_iff.mpr ha
    omega
  rw [← he, uniqueRaw, Bool.and_eq_true, hc]
  simp only [allF, hp, List.all_eq_true, compatible_iff, List.forall_mem_map]
  constructor
  · rintro ⟨hn, hu⟩
    refine ⟨hn.map_on ?_, fun a ha b hb h => congrArg readEdge (hu a ha b hb h)⟩
    intro a ha b hb h
    exact hu a ha b hb (by rw [h]; exact .inl ⟨rfl, rfl⟩)
  · rintro ⟨hn, hu⟩
    exact ⟨List.Nodup.of_map _ hn, fun a ha b hb h =>
      List.inj_on_of_nodup_map hn ha hb (hu a ha b hb h)⟩

private def contains (L u : Bits) : Bool :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) u L

private theorem contains_iff {L : Bits} {l : List ℕ} (hL : bitDecode L = some l) (u : Bits) :
    contains L u = true ↔ decodeNat u ∈ l := by
  rw [contains, anyF_decode hL (Q := fun v => decide (decodeNat u = v))
    fun _ _ h => by rw [Option.some.inj h]]
  simp

private def separates (p L : Bits) : Bool :=
  contains L (firstFrame p) && !contains L (afterFrame p)

private def demand (ctx p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame ctx)) &&
    decide (decodeNat (afterFrame p) < decodeNat (firstFrame ctx)) &&
    anyF separates p (afterFrame ctx)

private theorem demand_iff {S : Bits} {s : List (List ℕ)} {r : Bits} {p : ℕ × ℕ}
    (hS : bitDecode S = some s) (hr : bitDecode r = some p) (N : Bits) :
    demand (delimit N ++ S) r = true ↔
      (p.1 < decodeNat N ∧ p.2 < decodeNat N) ∧ ∃ l ∈ s, p.1 ∈ l ∧ p.2 ∉ l := by
  classical
  obtain ⟨hu, hv⟩ := decode_pair_fields hr
  have hs : ∀ L l, bitDecode L = some l → separates r L =
      decide (p.1 ∈ (l : List ℕ) ∧ p.2 ∉ l) := by
    intro L l hL
    rw [Bool.eq_iff_iff, separates, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      contains_iff hL, contains_iff hL, Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq]
  simp only [demand, firstFrame_delimit, afterFrame_delimit, anyF_decode hS hs,
    Option.some.inj hu, Option.some.inj hv, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]

private def preserves (r L : Bits) : Bool :=
  contains L (firstFrame r) == contains L (firstFrame (afterFrame r))

private def payment (S r b : Bits) : Bool :=
  allF preserves r S || decide ((readEdge r).2.2 = decodeNat b)

private theorem payment_iff {S E B : Bits} {s : List (List ℕ)} {es : List Edge} {bs : List ℕ}
    (hS : bitDecode S = some s) (hE : bitDecode E = some es) (hB : bitDecode B = some bs) :
    all2 payment S E B = true ↔ List.Forall₂ (fun e b => Safe s e ∨ e.2.2 = b) es bs := by
  classical
  have hp : ∀ r b e t, bitDecode r = some e → bitDecode (α := ℕ) b = some t →
      payment S r b = decide (Safe s e ∨ e.2.2 = t) := by
    intro r b e t hr hb
    have hl : ∀ L l, bitDecode L = some l → preserves r L =
        decide (e.1 ∈ (l : List ℕ) ↔ e.2.1 ∈ l) := by
      intro L l hL
      rw [Bool.eq_iff_iff, preserves, beq_iff_eq, Bool.eq_iff_iff, contains_iff hL,
        contains_iff hL, decide_eq_true_eq, ← readEdge_eq hr]
      rfl
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [payment, allF_decode hS hl, readEdge_eq hr, Option.some.inj hb,
      Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, Safe]
  rw [all2_decode hE hB hp, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private def edgeOk (N r : Bits) : Bool :=
  let e := readEdge r
  decide (e.1 < decodeNat N) && decide (e.2.1 < decodeNat N) && !decide (e.1 = e.2.1)

private def check (x w : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame (afterFrame x))
  uniqueRaw E && allF edgeOk (firstFrame x) E && !K.isEmpty &&
    allF demand (delimit (firstFrame x) ++ firstFrame w) (firstFrame (afterFrame (afterFrame x))) &&
    all2 payment (firstFrame w) E (afterFrame (afterFrame w)) &&
    !decide (decodeNat K < decodeNat (firstFrame (afterFrame w)))

private theorem check_iff {x w : Bits} {i : MultiCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ WellFormed i ∧ Valid i c := by
  classical
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hS, hw₁⟩ := decode_pair_fields hw
  obtain ⟨ht, hB⟩ := decode_pair_fields hw₁
  have he : ∀ r e, bitDecode r = some e → edgeOk (firstFrame x) r =
      decide ((e : Edge).1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) := by
    intro r e hr
    rw [Bool.eq_iff_iff]
    simp [edgeOk, readEdge_eq hr, Option.some.inj hn, and_assoc]
  have hp : ∀ r p, bitDecode r = some p → demand (delimit (firstFrame x) ++ firstFrame w) r =
      decide (((p : ℕ × ℕ).1 < i.1 ∧ p.2 < i.1) ∧ ∃ L ∈ c.1, p.1 ∈ L ∧ p.2 ∉ L) := by
    intro r p hr
    rw [Bool.eq_iff_iff, demand_iff hS hr, Option.some.inj hn, decide_eq_true_eq]
  have hk : ∀ k : Bits, (!k.isEmpty) = true ↔ 0 < decodeNat k := fun k => by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]; simp
  simp only [check, Bool.and_eq_true, uniqueRaw_iff hE, allF_decode hE he, allF_decode hP hp,
    List.all_eq_true, decide_eq_true_eq, hk, payment_iff hS hE hB, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Option.some.inj ht, Option.some.inj hK, WellFormed, Valid,
    SameEnds, forall_and]
  tauto

open Cslib.Complexity.Karp in
private def totalOk (r : Bits) : Bool := SSVerify.ssCheck r (FrameMap.frameMarks (afterFrame r))

open Cslib.Complexity.Karp in
private theorem totalOk_iff (r : Bits) :
    totalOk r = true ↔ ∃ bs : List ℕ, r = bitEncode (bs.sum, bs) := by
  have enc (t : ℕ) (bs : List ℕ) : encodeSS bs t = bitEncode (t, bs) := by
    change _ = delimit (encodeNat t) ++ bitEncode bs
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]; rfl
  have spec (t : ℕ) (bs : List ℕ) : totalOk (bitEncode (t, bs)) = true ↔ bs.sum = t := by
    have ha : afterFrame (bitEncode (t, bs)) = ((bs.map encodeNat).map delimit).flatten := by
      rw [← enc, encodeSS, afterFrame_delimit, List.flatMap_def, List.map_map]; rfl
    rw [totalOk, ha, FrameMap.frameMarks_frames, List.length_map, ← enc, SSVerify.ssCheck_encode,
      Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]
  constructor
  · intro h
    cases hd : SSVerify.decodeSS r with
    | none => simp [totalOk, SSVerify.ssCheck, hd] at h
    | some a =>
      obtain ⟨bs, t⟩ := a
      rw [SSVerify.decodeSS_eq_some, enc] at hd
      subst r
      exact ⟨bs, by rw [(spec _ _).mp h]⟩
  · rintro ⟨bs, rfl⟩
    exact (spec _ _).mpr rfl

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MultiCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2 && totalOk (afterFrame q.2)

/-! ### Polynomial running time -/

private theorem polyUnique {E : Bits → Bits} (hE : IsPolyTime E) :
    IsPolyTime fun x => uniqueRaw (E x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := f.comp f
  have v := (f.comp a).comp f
  have y := a.comp f
  have z := (a.comp a).comp f
  have h : IsPolyTime fun x => compatible (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq u y) (polyNatEq v z))
      (combine Bool.and (polyNatEq u z) (polyNatEq v y))))
      (polyNatEq (StreamScan.polyAppend f (polyConst [true]))
        (StreamScan.polyAppend a (polyConst [true])))
  exact combine Bool.and
    ((StreamScan.polyPair hE (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false))
    (polyAllF (P := fun es r => allF compatible r es) (polyAllF h a f) hE hE)

private theorem polyContains {L u : Bits → Bits} (hL : IsPolyTime L) (hu : IsPolyTime u) :
    IsPolyTime fun x => contains (L x) (u x) :=
  polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y))
    (polyNatEq polyFirstFrame polyAfterFrame) hu hL

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun x => check (X x) (W x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := (a.comp a).comp f
  have edge : IsPolyTime fun x => edgeOk (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (polyNatLt u f) (polyNatLt v f)) (polyNotB (polyNatEq u v))
  have sep : IsPolyTime fun x => separates (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyContains a (f.comp f)) (polyNotB (polyContains a (f.comp a)))
  have dem : IsPolyTime fun x => demand (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (polyNatLt u (f.comp f)) (polyNatLt (a.comp a) (f.comp f)))
      (polyAnyF sep a (f.comp a))
  have keep : IsPolyTime fun x => preserves (firstFrame x) (afterFrame x) :=
    combine (· == ·) (polyContains a (f.comp f)) (polyContains a ((f.comp a).comp f))
  have pay : IsPolyTime fun x => payment (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    combine Bool.or (polyAllF keep u f) (polyNatEq ((u.comp a).comp a) (a.comp a))
  have n := hx.comp f
  have e := hx.comp u
  have k := ((hx.comp a).comp a).comp a
  have s := hw.comp f
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyUnique e) (polyAllF edge n e)) (polyNotB (k.comp polyIsEmpty)))
    (polyAllF dem (polyPack n s) (hx.comp v))) (polyAll2 pay s e ((hw.comp a).comp a)))
    (polyNotB (polyNatLt k (hw.comp u)))

private theorem polyVerify : IsPolyTime verify := by
  have raw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  have r := w.comp polyAfterFrame
  have ht : IsPolyTime fun q => totalOk (afterFrame (StreamScan.unframeBits (afterFrame q))) :=
    (StreamScan.polyPair r ((r.comp polyAfterFrame).comp (StreamScan.polyScan _ _ _))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable MultiCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
      (polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyCheck x w)) ht) ?_
  rintro ⟨u, v⟩
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode u) ++ bitEncode v)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode u) ++ bitEncode v))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-! ### Certificate size and membership -/

open MinimumEquivalentDigraph in
private theorem cert_length {x : Bits} {i : MultiCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (h : Valid i c) (hs : c.2.2.sum = c.2.1)
    (hl : c.1.length = i.2.2.1.length)
    (hb : ∀ L ∈ c.1, L.length ≤ 2 * i.2.1.length + 1 ∧ ∀ v ∈ L, v < i.1) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨N, y, hy, hn, hd⟩ := decoded_pair_parts hx
  obtain ⟨E, z, hz, he, hd'⟩ := decoded_pair_parts hd
  obtain ⟨P, K, hk, hp, ht⟩ := decoded_pair_parts hd'
  have hxlen : x.length =
      2 * N.length + 1 + (2 * E.length + 1 + (2 * P.length + 1 + K.length)) := by
    rw [hy, hz, hk]; simp only [List.length_append, length_delimit]
  have hn' := size_decodeNat_le N
  have hk' := size_decodeNat_le K
  rw [Option.some.inj hn] at hn'
  rw [Option.some.inj ht] at hk'
  have he' := decoded_list_length_le he
  have hp' := decoded_list_length_le hp
  let m := x.length + 1
  have he₁ : i.2.1.length ≤ m := he'.trans (by unfold m; omega)
  have hp₁ : c.1.length ≤ m := hl.le.trans (hp'.trans (by unfold m; omega))
  have hn₁ : i.1.size ≤ m := hn'.trans (by unfold m; omega)
  have ht₁ : c.2.1.size ≤ m := (Nat.size_le_size h.2.2).trans (hk'.trans (by unfold m; omega))
  have hL : (bitEncode c.1).length ≤ m * (2 * ((2 * m + 1) * (2 * m + 1)) + 1) := by
    refine (length_encode_list_le c.1 ((2 * m + 1) * (2 * m + 1)) ?_).trans
      (Nat.mul_le_mul_right _ hp₁)
    intro L hL
    obtain ⟨hlen, hlt⟩ := hb L hL
    exact (list_nat_encode_length_le L m fun v hv =>
      (Nat.size_le_size (hlt v hv).le).trans hn₁).trans (Nat.mul_le_mul_right _ (by omega))
  have hB : (bitEncode c.2.2).length ≤ m * (2 * m + 1) := by
    refine (list_nat_encode_length_le c.2.2 m ?_).trans (Nat.mul_le_mul_right _
      (h.2.1.length_eq.symm.le.trans he₁))
    intro b hmem
    exact (Nat.size_le_size ((List.le_sum_of_mem hmem).trans hs.le)).trans ht₁
  change (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++ bitEncode c.2.2)).length ≤
    64 * m ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  unfold m at *
  ring_nf at hL hB ⊢
  omega

/-- **MULTI-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem multiCut_mem_NP :
    multiCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiCutInstance) x with
  | none => simp [multiCutDec, hx, verify]
  | some i =>
    simp only [multiCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, h, hs, hl, hb⟩ := complete hw hf
      refine ⟨bitEncode c, by simpa using cert_length hx h hs hl hb, ?_⟩
      have hc := (check_iff hx (bitDecode_bitEncode c)).mpr ⟨hw, h⟩
      have ht : totalOk (afterFrame (bitEncode c)) = true := by
        rw [totalOk_iff, show afterFrame (bitEncode c) = bitEncode c.2 from afterFrame_delimit _ _]
        exact ⟨c.2.2, by rw [hs]⟩
      simp [verify, hx, hc, ht]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
          check_iff hx hw, totalOk_iff] at hv
        obtain ⟨⟨hi, hc⟩, bs, he⟩ := hv
        have hd := (decode_pair_fields hw).2
        rw [he, bitDecode_bitEncode, Option.some.injEq] at hd
        exact ⟨hi, sound hc (by rw [← hd])⟩

end MetaMathlibExt.Complexity.NPComplete.MultiCut
