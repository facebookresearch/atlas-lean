/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThresholdEditingDefs
import CSLibExt.Complexity.NPComplete.ThresholdGraphEquiv
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# THRESHOLD EDITING belongs to NP

The certificate consists of a GRAPH COLORING witness for `(n, E, n)` to check the input graph,
and a list `D` of at most `K` edits. The edited graph has the edges listed in exactly one of
`E` and `D`, ignoring orientations and repetitions. We check pairs of its edges for alternating
squares, using only the frames in `E` and `D`, never a loop of length `n` or `K`. If `K ≥ |E|`,
deleting every edge suffices; otherwise the edit list is even shorter. Each endpoint needs at
most the binary size of `n`, so even a sparse graph with many isolated vertices has a short
certificate when feasible.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdEditing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open scoped symmDiff

private abbrev Edges := List (ℕ × ℕ)

/-! ### A test on pairs of edges -/

-- For each way of pairing the ends across two edges, one cross pair coincides or is adjacent.
private def Cross {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a x b y, G.Adj a x → G.Adj b y → a = y ∨ G.Adj a y ∨ x = b ∨ G.Adj x b

private theorem cross_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    Cross G ↔ ThresholdNumber.IsThresholdGraph G := by
  rw [ThresholdNumber.isThresholdGraph_iff]
  constructor
  · intro h
    have exclude {F : SimpleGraph (Fin 4)} (bad : ¬ Cross F) : ¬ F ⊴ G := by
      rintro ⟨f⟩
      apply bad
      intro a x b y ax by'
      simpa only [f.injective.eq_iff, f.map_rel_iff] using
        h (f a) (f x) (f b) (f y) (f.map_rel_iff.mpr ax) (f.map_rel_iff.mpr by')
    apply G.isThresholdGraph_iff_forbidden.mpr
    exact ⟨exclude (by unfold Cross; decide +kernel), exclude (by unfold Cross; decide +kernel),
      exclude (by unfold Cross; decide +kernel)⟩
  · rintro ⟨w, t, hw⟩ a x b y ax by'
    by_contra! hn
    obtain ⟨ay, nay, xb, nxb⟩ := hn
    have h₁ := (hw a x ax.ne).mp ax
    have h₂ := (hw b y by'.ne).mp by'
    have h₃ := not_lt.mp (mt (hw a y ay).mpr nay)
    have h₄ := not_lt.mp (mt (hw x b xb).mpr nxb)
    linarith

private theorem diff_edges {n : ℕ} (G H : SimpleGraph (Fin n)) :
    (G ∆ H).edgeSet = G.edgeSet ∆ H.edgeSet := by
  rw [symmDiff_def, edgeSet_sup, edgeSet_sdiff, edgeSet_sdiff]; rfl

private theorem edit_cost (n : ℕ) (D : Edges) : (edgeGraph n D).edgeSet.ncard ≤ D.length := by
  let L := D.map fun p => s(p.1, p.2)
  have sub : Sym2.map Fin.val '' (edgeGraph n D).edgeSet ⊆ (↑L.toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | mk a b =>
      rw [mem_edgeSet, edgeGraph, fromRel_adj] at he
      simp only [L, Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
      rcases he.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le L).trans (List.length_map ..).le

-- List one representative of each unordered edge, in an arbitrary orientation.
private theorem list_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ D : Edges, D.length = G.edgeSet.ncard ∧ edgeGraph n D = G ∧
      ∀ p ∈ D, p.1 < n ∧ p.2 < n := by
  classical
  let ends := fun e : Sym2 (Fin n) => (e.out.1.val, e.out.2.val)
  refine ⟨G.edgeFinset.toList.map ends, ?_, ?_, ?_⟩
  · simp [edgeFinset, Set.ncard_eq_toFinset_card']
  · ext a b
    simp only [edgeGraph, fromRel_adj, List.mem_map, Finset.mem_toList, mem_edgeFinset]
    have back (u v : Fin n) (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet)
        (eq : ends e = (u.val, v.val)) : G.Adj u v := by
      have h₁ : e.out.1 = u := Fin.ext (congrArg Prod.fst eq)
      have h₂ : e.out.2 = v := Fin.ext (congrArg Prod.snd eq)
      rw [← h₁, ← h₂, ← mem_edgeSet, Sym2.mk_fst_out_snd_out]
      exact he
    constructor
    · rintro ⟨_, ⟨e, he, eq⟩ | ⟨e, he, eq⟩⟩
      · exact back a b e he eq
      · exact (back b a e he eq).symm
    · intro hab
      refine ⟨hab.ne, ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨s(a, b), hab, by simp [ends, h₁, h₂]⟩
      · exact Or.inr ⟨s(a, b), hab, by simp [ends, h₁, h₂]⟩
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨e.out.1.isLt, e.out.2.isLt⟩

private theorem short_edits {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : ThresholdEditingFeasible (n, E, K)) :
    ∃ D : Edges, D.length ≤ K ∧ D.length ≤ E.length ∧ (∀ p ∈ D, p.1 < n ∧ p.2 < n) ∧
      Cross (edgeGraph n E ∆ edgeGraph n D) := by
  by_cases h : E.length ≤ K
  · refine ⟨E, h, le_rfl, fun p hp => ⟨(hw.2 p hp).1, (hw.2 p hp).2.1⟩, ?_⟩
    rw [symmDiff_self]
    exact fun _ _ _ _ ax => False.elim ax
  obtain ⟨H, ht, hk⟩ := hf
  obtain ⟨D, hl, eq, hb⟩ := list_graph (edgeGraph n E ∆ H)
  rw [diff_edges] at hl
  have hd : D.length ≤ K := hl.le.trans hk
  refine ⟨D, hd, hd.trans (le_of_not_ge h), hb, ?_⟩
  rw [eq, symmDiff_symmDiff_cancel_left, cross_iff]
  exact ht

/-! ### The decoded test -/

private def square {α : Type} (eq adj : α → α → Bool) (a x b y : α) : Bool :=
  !(adj a x && adj b y) ||
    ((eq a y || (adj a y || (eq x b || adj x b))) &&
      (eq a b || (adj a b || (eq x y || adj x y))))

private def toggle (same orig edit : Bool) : Bool :=
  !same && ((orig && !edit) || (edit && !orig))

private def listed (E : Edges) (a b : ℕ) : Bool := decide ((a, b) ∈ E ∨ (b, a) ∈ E)

private def test (E D : Edges) (p q : ℕ × ℕ) : Bool :=
  square (fun a b => decide (a = b))
    (fun a b => toggle (decide (a = b)) (listed E a b) (listed D a b)) p.1 p.2 q.1 q.2

private theorem test_iff {n : ℕ} (E D : Edges) (a x b y : Fin n) :
    test E D (a.val, x.val) (b.val, y.val) = true ↔
      let H := edgeGraph n E ∆ edgeGraph n D
      H.Adj a x → H.Adj b y →
        (a = y ∨ H.Adj a y ∨ x = b ∨ H.Adj x b) ∧
        (a = b ∨ H.Adj a b ∨ x = y ∨ H.Adj x y) := by
  have edge (u v : Fin n) : toggle (decide (u.val = v.val)) (listed E u.val v.val)
      (listed D u.val v.val) = true ↔ (edgeGraph n E ∆ edgeGraph n D).Adj u v := by
    simp only [toggle, listed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, symmDiff_def, sup_adj, sdiff_adj, edgeGraph,
      fromRel_adj, Fin.val_inj, ne_eq]
    tauto
  simp only [test, square, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    ← Bool.not_eq_true, edge, decide_eq_true_eq]
  simp only [Fin.val_inj]
  tauto

private def passes (E D : Edges) : Bool :=
  (E ++ D).all fun p => (E ++ D).all (test E D p)

private theorem passes_sound {n : ℕ} {E D : Edges} (h : passes E D = true) :
    Cross (edgeGraph n E ∆ edgeGraph n D) := by
  simp only [passes, List.all_eq_true] at h
  have covers {u v : Fin n} (e : (edgeGraph n E ∆ edgeGraph n D).Adj u v) :
      (u.val, v.val) ∈ E ++ D ∨ (v.val, u.val) ∈ E ++ D := by
    simp only [symmDiff_def, sup_adj, sdiff_adj, edgeGraph, fromRel_adj] at e
    simp only [List.mem_append]
    tauto
  intro a x b y ax by'
  rcases covers ax with hx | hx <;> rcases covers by' with hy | hy
  · exact ((test_iff E D a x b y).mp (h _ hx _ hy) ax by').1
  · exact ((test_iff E D a x y b).mp (h _ hx _ hy) ax by'.symm).2
  · have hp := ((test_iff E D x a b y).mp (h _ hx _ hy) ax.symm by').2
    tauto
  · have hp := ((test_iff E D x a y b).mp (h _ hx _ hy) ax.symm by'.symm).1
    tauto

private theorem passes_complete {n : ℕ} {E D : Edges}
    (bounds : ∀ p ∈ E ++ D, p.1 < n ∧ p.2 < n)
    (h : Cross (edgeGraph n E ∆ edgeGraph n D)) : passes E D = true := by
  simp only [passes, List.all_eq_true]
  intro p hp q hq
  apply (test_iff E D ⟨p.1, (bounds p hp).1⟩ ⟨p.2, (bounds p hp).2⟩
    ⟨q.1, (bounds q hq).1⟩ ⟨q.2, (bounds q hq).2⟩).mpr
  exact fun ax by' => ⟨h _ _ _ _ ax by', h _ _ _ _ ax by'.symm⟩

/-! ### The same test on frames of the input and certificate -/

private abbrev Bits := List Bool

private def same (a b : Bits) := decide (decodeNat a = decodeNat b)

private def matchesPair (p q : Bits) : Bool :=
  (same (firstFrame p) (firstFrame q) && same (afterFrame p) (afterFrame q)) ||
    (same (firstFrame p) (afterFrame q) && same (afterFrame p) (firstFrame q))

private def lookupEdge (E a b : Bits) := anyF matchesPair (delimit a ++ b) E

private def rawAdj (E D a b : Bits) := toggle (same a b) (lookupEdge E a b) (lookupEdge D a b)

private def cell (c q : Bits) : Bool :=
  square same (rawAdj (firstFrame (firstFrame c)) (afterFrame (firstFrame c)))
    (firstFrame (afterFrame c)) (afterFrame (afterFrame c)) (firstFrame q) (afterFrame q)

private def row (c p : Bits) : Bool :=
  allF cell (delimit c ++ p) (firstFrame c ++ afterFrame c)

private def scanEdges (E D : Bits) := allF row (delimit E ++ D) (E ++ D)

private theorem lookupEdge_eq {E : Edges} {s : Bits} (h : bitDecode s = some E) (a b : Bits) :
    lookupEdge s a b = listed E (decodeNat a) (decodeNat b) := by
  let Q := fun p : ℕ × ℕ => decide (p = (decodeNat a, decodeNat b) ∨ p = (decodeNat b, decodeNat a))
  unfold lookupEdge
  rw [anyF_decode (Q := Q) h]
  · rw [Bool.eq_iff_iff]
    simp [Q, listed, exists_or, and_or_left]
  · rintro q ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [Bool.eq_iff_iff]
    simp only [matchesPair, same, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Q, Prod.mk.injEq, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    grind

private theorem append_edges {E D : Edges} {s t : Bits} (hs : bitDecode s = some E)
    (ht : bitDecode t = some D) : bitDecode (s ++ t) = some (E ++ D) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨cs, hc, hn⟩ := Option.bind_eq_some_iff.mp ht
  change (undelimitBlocks (s ++ t)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hb, blocks_decode_sound hc, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp hm) (List.mapM_eq_some_iff_forall₂.mp hn))

private theorem scanEdges_eq {E D : Edges} {s t : Bits} (hs : bitDecode s = some E)
    (ht : bitDecode t = some D) : scanEdges s t = passes E D := by
  have both := append_edges hs ht
  refine allF_decode both fun p u hp => ?_
  simp only [row, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode both fun q v hq => ?_
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [cell, firstFrame_delimit, afterFrame_delimit, test, square, rawAdj, same,
    lookupEdge_eq hs, lookupEdge_eq ht, Option.some.inj hp₁, Option.some.inj hp₂,
    Option.some.inj hq₁, Option.some.inj hq₂]

/-! ### The verifier -/

private def fields (N E K C D : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C &&
    !frameLt K D && scanEdges E D

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ThresholdEditingInstance) q.1).isSome &&
    (bitDecode (α := Edges × Edges) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff {x w : Bits} {n K : ℕ} {E C D : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, D)) :
    verify (x, w) = true ↔
      (GraphColoring.Verification.ok n n E C = true ∧ D.length ≤ K) ∧ passes E D = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hd⟩ := decode_pair_fields hw
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields,
    GraphColoring.Verification.gcCheck, hg, hc, frameLt_decode hd, Option.some.inj hk,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, scanEdges_eq he hd]

private theorem polyLookup {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => lookupEdge (E s) (a s) (b s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hm : IsPolyTime fun s => matchesPair (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (r.comp f)) (polyNatEq (f.comp r) (r.comp r)))
      (combine Bool.and (polyNatEq (f.comp f) (r.comp r)) (polyNatEq (f.comp r) (r.comp f)))
  exact polyAnyF hm (polyPack ha hb) hE

private theorem polyAdj {E D a b : Bits → Bits} (hE : IsPolyTime E) (hD : IsPolyTime D)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => rawAdj (E s) (D s) (a s) (b s) := by
  have orig := polyLookup hE ha hb
  have edit := polyLookup hD ha hb
  exact combine Bool.and (polyNotB (polyNatEq ha hb)) (combine Bool.or
    (combine Bool.and orig (polyNotB edit)) (combine Bool.and edit (polyNotB orig)))

private theorem polyCell : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have he := (f.comp f).comp f
  have hd := (f.comp f).comp r
  have ha := (f.comp r).comp f
  have hx := (f.comp r).comp r
  have hb := r.comp f
  have hy := r.comp r
  exact combine Bool.or (polyNotB (combine Bool.and (polyAdj he hd ha hx) (polyAdj he hd hb hy)))
    (combine Bool.and
      (combine Bool.or (polyNatEq ha hy) (combine Bool.or (polyAdj he hd ha hy)
        (combine Bool.or (polyNatEq hx hb) (polyAdj he hd hx hb))))
      (combine Bool.or (polyNatEq ha hb) (combine Bool.or (polyAdj he hd ha hb)
        (combine Bool.or (polyNatEq hx hy) (polyAdj he hd hx hy)))))

private theorem polyFields {N E K C D : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hd : IsPolyTime D) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (D s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have rows : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF polyCell (polyPack f r) (StreamScan.polyAppend (f.comp f) (f.comp r))
  have scan := polyAllF rows (polyPack he hd) (StreamScan.polyAppend he hd)
  have color := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and color (polyNotB (polyFrameLt hk hd))) scan

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have es : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inputs : PolyDecodable ThresholdEditingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod es polyDecodable_nat)
  have checks := polyFields (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame) (w.comp polyAfterFrame)
  have raw := combine Bool.and (combine Bool.and (inputs _ x) (polyDecodable_prod es es _ w)) checks
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw raw ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Size and correctness -/

private theorem edit_length {n : ℕ} {D : Edges} (hb : ∀ p ∈ D, p.1 < n ∧ p.2 < n) :
    (bitEncode D).length ≤ D.length * (6 * n.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  induction D with
  | nil => simp
  | cons p D ih =>
    obtain ⟨hu, hv⟩ := hb p List.mem_cons_self
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hv.le
    have := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem cert_length {x : Bits} {n K : ℕ} {E C D : Edges}
    (hx : bitDecode x = some (n, E, K)) (hc : C.length = E.length)
    (colors : ∀ p ∈ C, p.1 < 2 * E.length ∧ p.2 < 2 * E.length)
    (hd : D.length ≤ E.length) (hb : ∀ p ∈ D, p.1 < n ∧ p.2 < n) :
    (bitEncode (C, D)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have he := decoded_middle_list_length_le hx
  have hs : n.size ≤ x.length := by
    obtain ⟨u, v, rfl, hu, _⟩ := decoded_pair_parts hx
    have eq : decodeNat u = n := Option.some.inj hu
    rw [← eq, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    omega
  have c := GraphColoring.Verification.witness_length_le C _ colors
  rw [hc] at c
  have d := (edit_length hb).trans (Nat.mul_le_mul (hd.trans he)
    (show 6 * n.size + 3 ≤ 6 * x.length + 3 by omega))
  have c' := c.trans (Nat.mul_le_mul he
    (show 6 * (2 * E.length) + 3 ≤ 6 * (2 * x.length) + 3 by omega))
  change (delimit (bitEncode C) ++ bitEncode D).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **THRESHOLD EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem thresholdEditing_mem_NP :
    thresholdEditingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThresholdEditingInstance) x with
  | none => simp [thresholdEditingDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [thresholdEditingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, hk, hd, hb, cross⟩ := short_edits hw hf
      have colorable : GraphColoring.GraphColoringFeasible (n, E, n) := by
        simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
          (edgeGraph n E).colorable_of_fintype
      obtain ⟨C, ok, hc, colors⟩ := GraphColoring.Verification.complete (n := n) (es := E)
        (K := n) hw colorable
      refine ⟨bitEncode (C, D), by simpa using cert_length hx hc colors hd hb,
        (verify_iff hx (bitDecode_bitEncode (C, D))).mpr ⟨⟨ok, hk⟩, passes_complete ?_ cross⟩⟩
      intro p hp
      rcases List.mem_append.mp hp with he | he
      · exact ⟨(hw.2 p he).1, (hw.2 p he).2.1⟩
      · exact hb p he
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Edges × Edges) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, D⟩ := c
        obtain ⟨⟨ok, hk⟩, pass⟩ := (verify_iff hx hw).mp hv
        refine ⟨(GraphColoring.Verification.sound ok).1, edgeGraph n E ∆ edgeGraph n D,
          (cross_iff _).mp (passes_sound pass), ?_⟩
        change ((edgeGraph n E).edgeSet ∆ (edgeGraph n E ∆ edgeGraph n D).edgeSet).ncard ≤ K
        rw [diff_edges, symmDiff_symmDiff_cancel_left]
        exact (edit_cost n D).trans hk

end MetaMathlibExt.Complexity.NPComplete.ThresholdEditing
