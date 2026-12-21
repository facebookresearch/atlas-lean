/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestDirectedPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# LONGEST DIRECTED PATH belongs to NP

The certificate lists each path vertex with the weight of the suffix starting there. The last
weight is zero. At every earlier entry we check an arc to the next vertex and one binary addition.
We inspect the rest of the list for repeated vertices, and likewise check uniqueness of ordered
endpoint pairs in the input, comparing decoded numbers rather than their raw encodings.

A simple path has at most one more vertex than there are listed arcs. This matters because the
vertex count itself is given in binary and need not be polynomial in the size of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Algorithms.Lean.DirectedAdjacency (pathWeight)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le
  frames_of_decode)

private abbrev Inst := LongestDirectedPathInstance
private abbrev Arc := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × ℕ
private abbrev Bits := List Bool

/-! ### Certificates on decoded instances -/

private def ends (a : Arc) := (a.1, a.2.1)

private theorem edge_iff {i : Inst} {u v : Fin i.1} :
    (Graph i).Edge u v ↔ ∃ a ∈ i.2.1, ends a = (u.val, v.val) := by
  simp [Cslib.Algorithms.Lean.DirectedAdjacency.Edge, Graph, ends]

private theorem weight_eq {i : Inst} (hw : WellFormed i) {u v : Fin i.1} {a : Arc}
    (ha : a ∈ i.2.1) (he : ends a = (u.val, v.val)) : arcLength i u v = a.2.2 := by
  unfold arcLength
  cases hf : i.2.1.find? (fun b => decide (b.1 = u.val ∧ b.2.1 = v.val)) with
  | none =>
    exact absurd (decide_eq_true (show a.1 = u.val ∧ a.2.1 = v.val from Prod.mk.inj he))
      (List.find?_eq_none.mp hf a ha)
  | some b =>
    have hb := List.find?_some hf
    simp only [decide_eq_true_eq] at hb
    have hh : ends b = (u.val, v.val) := Prod.ext hb.1 hb.2
    have hba := List.inj_on_of_nodup_map hw.1 (List.mem_of_find?_eq_some hf) ha
      (hh.trans he.symm)
    subst b
    rfl

-- Consecutive entries must use an arc of the specified weight difference.
private def Link (i : Inst) (e f : Entry) : Prop :=
  ∃ a ∈ i.2.1, ends a = (e.1, f.1) ∧ a.2.2 + f.2 = e.2

private def Links (i : Inst) : List Entry → Prop
  | [] => True
  | [e] => e.1 = i.2.2.2.2 ∧ e.2 = 0
  | e :: f :: l => Link i e f ∧ Links i (f :: l)

private def Valid (i : Inst) (l : List Entry) : Prop :=
  (l.map Prod.fst).Nodup ∧ Links i l

private def Certifies (i : Inst) : List Entry → Prop
  | [] => False
  | e :: l => e.1 = i.2.2.2.1 ∧ i.2.2.1 ≤ e.2 ∧ Valid i (e :: l)

private theorem path_of_links {i : Inst} (hw : WellFormed i) :
    ∀ {l : List Entry} {e : Entry}, Links i (e :: l) →
      ∃ (u t : Fin i.1) (p : List (Fin i.1)), u.val = e.1 ∧ t.val = i.2.2.2.2 ∧
        p.IsChainFromTo (Graph i).Edge u t ∧ p.map Fin.val = (e :: l).map Prod.fst ∧
        pathWeight (arcLength i) p = e.2
  | [], e, h => by
    rw [Links] at h
    let t : Fin i.1 := ⟨i.2.2.2.2, hw.2.2.2.2⟩
    exact ⟨t, t, [t], h.1.symm, rfl, List.isChainFromTo_singleton,
      by simp [t, h.1], h.2.symm⟩
  | f :: l, e, h => by
    rw [Links] at h
    obtain ⟨⟨a, ha, he, hs⟩, hl⟩ := h
    obtain ⟨v, t, p, hv, ht, hc, hm, hp⟩ := path_of_links hw hl
    let u : Fin i.1 := ⟨a.1, (hw.2.1 a ha).1⟩
    have hu : u.val = e.1 := (Prod.mk.inj he).1
    have huv : ends a = (u.val, v.val) := by rw [hu, hv, he]
    refine ⟨u, t, u :: p, hu, ht, hc.cons (edge_iff.mpr ⟨a, ha, huv⟩), ?_, ?_⟩
    · rw [List.map_cons, hm, hu]; rfl
    · cases p with
      | nil => exact absurd rfl hc.ne_nil
      | cons b p =>
        have hb : b = v := hc.head_eq
        subst b
        rw [pathWeight, weight_eq hw ha huv, hp, hs]

private theorem sound {i : Inst} (hw : WellFormed i) {l : List Entry} (h : Certifies i l) :
    LongestDirectedPathFeasible i := by
  cases l with
  | nil => exact False.elim h
  | cons e l =>
    obtain ⟨he, hk, hd, hl⟩ := h
    obtain ⟨u, t, p, hu, ht, hc, hm, hp⟩ := path_of_links hw hl
    exact ⟨u, t, hu.trans he, ht, p, hc, List.Nodup.of_map Fin.val (hm.symm ▸ hd), hp.symm ▸ hk⟩

private def label (i : Inst) : List (Fin i.1) → List Entry
  | [] => []
  | u :: p => (u.val, pathWeight (arcLength i) (u :: p)) :: label i p

private theorem label_vertices (i : Inst) (p : List (Fin i.1)) :
    (label i p).map Prod.fst = p.map Fin.val := by
  induction p <;> simp_all [label]

private theorem label_links {i : Inst} (hw : WellFormed i) {t : Fin i.1} (ht : t.val = i.2.2.2.2) :
    ∀ {p : List (Fin i.1)} {s}, p.IsChainFromTo (Graph i).Edge s t → Links i (label i p)
  | [], _, hc => absurd rfl hc.ne_nil
  | [u], _, hc => by
    have hu : u = t := hc.getLast_eq
    exact ⟨hu ▸ ht, rfl⟩
  | u :: v :: p, _, hc => by
    obtain ⟨a, ha, he⟩ := edge_iff.mp (List.isChain_cons_cons.mp hc.isChain).1
    refine ⟨⟨a, ha, he, ?_⟩, label_links hw ht hc.of_cons_cons⟩
    change a.2.2 + pathWeight (arcLength i) (v :: p) = pathWeight (arcLength i) (u :: v :: p)
    rw [pathWeight, weight_eq hw ha he]

private theorem complete {i : Inst} (hw : WellFormed i) (hf : LongestDirectedPathFeasible i) :
    ∃ l, Certifies i l := by
  obtain ⟨s, t, hs, ht, p, hc, hd, hk⟩ := hf
  have hnd : ((label i p).map Prod.fst).Nodup := by
    rw [label_vertices]; exact hd.map Fin.val_injective
  cases p with
  | nil => exact absurd rfl hc.ne_nil
  | cons u p =>
    have hu : u = s := hc.head_eq
    exact ⟨label i (u :: p), (congrArg Fin.val hu).trans hs, hk, hnd, label_links hw ht hc⟩

/-! ### Checking all nonempty suffixes of a list of frames -/

-- A live state contains a framed context and the unprocessed suffix. The empty string is an
-- absorbing failure state. No step needs to enlarge a live state.
private def advance (P : Bits → Bool) (s : Bits) : Bits :=
  if !s.isEmpty && ((afterFrame s).isEmpty || P s) then
    delimit (firstFrame s) ++ afterFrame (afterFrame s)
  else []

private def scanList (P : Bits → Bool) (c w : Bits) : Bool :=
  let s := delimit c ++ w
  !((advance P)^[(bitEncode s).length + 1] s).isEmpty

private theorem polyScanList {P : Bits → Bool} {C W : Bits → Bits}
    (hP : IsPolyTime P) (hC : IsPolyTime C) (hW : IsPolyTime W) :
    IsPolyTime fun s => scanList P (C s) (W s) := by
  have hstep : IsPolyTime (advance P) :=
    polyIte (combine Bool.and (polyNotB polyIsEmpty)
      (combine Bool.or (polyAfterFrame.comp polyIsEmpty) hP))
      (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)) (polyConst [])
  have hiter := hstep.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_afterFrame_le (afterFrame s)
    unfold advance
    split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega
  exact polyNotB (((polyPack hC hW).comp hiter).comp polyIsEmpty)

private theorem live (c w : Bits) : (delimit c ++ w).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro h
  have := congrArg List.length h
  simp [length_delimit] at this

private theorem nil_bits {α : Type} [BitstringEncoding α] {w : Bits}
    (h : bitDecode w = some ([] : List α)) : w = [] := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode h
  cases hbs; rfl

private theorem cons_bits {α : Type} [BitstringEncoding α] {w : Bits} {a : α} {l : List α}
    (h : bitDecode w = some (a :: l)) :
    ∃ b r, w = delimit b ++ r ∧ bitDecode b = some a ∧ bitDecode r = some l := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode h
  cases hbs with
  | @cons b _ bs _ hb hr =>
    refine ⟨b, (bs.map delimit).flatten, by simp, hb, ?_⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hr

private theorem scanList_iff {α : Type} [BitstringEncoding α] (P : Bits → Bool) (c : Bits)
    (R : List α → Prop) (hnil : R [])
    (hcons : ∀ (b r : Bits) (a : α) (l : List α), bitDecode b = some a → bitDecode r = some l →
      (P (delimit c ++ (delimit b ++ r)) = true ∧ R l ↔ R (a :: l)))
    {w : Bits} {l : List α} (hw : bitDecode w = some l) : scanList P c w = true ↔ R l := by
  suffices ∀ k, l.length ≤ k → (((advance P)^[k] (delimit c ++ w)).isEmpty = false ↔ R l) by
    simp only [scanList, Bool.not_eq_true']
    apply this
    have := decoded_list_length_le hw
    rw [length_bitEncode_bits, List.length_append]
    omega
  induction l generalizing w with
  | nil =>
    intro k _
    obtain rfl := nil_bits hw
    have hfix : advance P (delimit c ++ []) = delimit c ++ [] := by
      simp only [advance, live, afterFrame_delimit, List.isEmpty_nil, Bool.true_or,
        Bool.not_false, Bool.true_and, ite_true, firstFrame_delimit, afterFrame_nil]
    rw [Function.iterate_fixed hfix k, live]
    exact iff_of_true rfl hnil
  | cons a l ih =>
    rintro (_ | k) hk
    · simp at hk
    obtain ⟨b, r, rfl, hb, hr⟩ := cons_bits hw
    rw [← hcons b r a l hb hr, Function.iterate_succ_apply]
    simp only [advance, live, afterFrame_delimit, Bool.not_false, Bool.false_or, Bool.true_and,
      firstFrame_delimit]
    split
    · rename_i h
      rw [ih hr k (by simpa using hk)]
      simp [h]
    · rename_i h
      have hfix : advance P [] = [] := by simp [advance]
      rw [Function.iterate_fixed hfix k]
      simp [h]

/-! ### Checks on raw bit strings -/

private def entry (q : Bits) : Entry := (decodeNat (firstFrame q), decodeNat (afterFrame q))
private def arc (q : Bits) : Arc := (decodeNat (firstFrame q), entry (afterFrame q))

private theorem read_entry {q : Bits} {e : Entry} (h : bitDecode q = some e) : entry q = e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem read_arc {q : Bits} {a : Arc} (h : bitDecode q = some a) : arc q = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (read_entry h₂)

-- The last three fields of the instance are the bound and the two distinguished vertices.
private def params (x : Bits) : Arc := arc (afterFrame (afterFrame x))
private def arcs (x : Bits) : Bits := firstFrame (afterFrame x)

private theorem input_fields {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ bitDecode (arcs x) = some i.2.1 ∧ params x = i.2.2 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hp⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hn, hE, read_arc hp⟩

private def sameEnds (p q : Bits) : Bool :=
  decide ((arc p).1 = (arc q).1) && decide ((arc p).2.1 = (arc q).2.1)

-- The context here is the raw vertex count.
private def arcStep (s : Bits) : Bool :=
  let b := firstFrame (afterFrame s)
  let a := arc b
  let n := decodeNat (firstFrame s)
  decide (a.1 < n) && decide (a.2.1 < n) && !decide (a.1 = a.2.1) &&
    !decide (a.2.2 = 0) && !anyF sameEnds b (afterFrame (afterFrame s))

private def checkInstance (x : Bits) : Bool :=
  let p := params x
  let n := decodeNat (firstFrame x)
  scanList arcStep (firstFrame x) (arcs x) && !decide (p.1 = 0) &&
    decide (p.2.1 < n) && decide (p.2.2 < n)

private theorem arcScan_iff {c w : Bits} {E : List Arc} (h : bitDecode w = some E) :
    scanList arcStep c w = true ↔ (E.map ends).Nodup ∧
      ∀ a ∈ E, a.1 < decodeNat c ∧ a.2.1 < decodeNat c ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2 := by
  refine scanList_iff arcStep c (fun l : List Arc => (l.map ends).Nodup ∧
    ∀ a ∈ l, a.1 < decodeNat c ∧ a.2.1 < decodeNat c ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2)
    (by simp) ?_ h
  intro b r a l hb hr
  have he : anyF sameEnds b r = l.any (fun f => decide (ends f = ends a)) := by
    refine anyF_decode hr fun q f hq => ?_
    simp [sameEnds, read_arc hb, read_arc hq, ends, eq_comm]
  simp only [arcStep, firstFrame_delimit, afterFrame_delimit, read_arc hb, he,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons, ← Bool.not_eq_true,
    List.any_eq_true, Nat.pos_iff_ne_zero, ne_eq]
  tauto

private theorem checkInstance_iff {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    checkInstance x = true ↔ WellFormed i := by
  obtain ⟨hn, hE, hp⟩ := input_fields hx
  simp only [checkInstance, Bool.and_eq_true, arcScan_iff hE, hn, hp, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Nat.pos_iff_ne_zero, WellFormed, ne_eq, and_assoc]
  rfl

private def sameVertex (b q : Bits) : Bool := decide ((entry q).1 = (entry b).1)

-- `w` starts with the two entries at which we check the arc `q`.
private def realizes (w q : Bits) : Bool :=
  let e := entry (firstFrame w)
  let f := entry (firstFrame (afterFrame w))
  let a := arc q
  decide (a.1 = e.1) && decide (a.2.1 = f.1) && decide (a.2.2 + f.2 = e.2)

-- The context here is the entire input. Empty tail means that we are at the destination.
private def pathStep (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  let b := firstFrame w
  let r := afterFrame w
  !anyF sameVertex b r &&
    (if r.isEmpty then decide ((entry b).1 = (params x).2.2) && decide ((entry b).2 = 0)
    else anyF realizes w (arcs x))

private theorem pathScan_iff {x w : Bits} {i : Inst} {l : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    scanList pathStep x w = true ↔ Valid i l := by
  obtain ⟨-, hE, hp⟩ := input_fields hx
  refine scanList_iff pathStep x (Valid i) (by simp [Valid, Links]) ?_ hw
  intro b r e l hb hr
  have hne : (!anyF sameVertex b r) = true ↔ e.1 ∉ l.map Prod.fst := by
    have he : anyF sameVertex b r = l.any fun f => decide (f.1 = e.1) := by
      refine anyF_decode hr fun q a hq => ?_
      simp [sameVertex, read_entry hb, read_entry hq]
    rw [he, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, List.mem_map]
    simp only [decide_eq_true_eq]
  simp only [pathStep, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, hne,
    read_entry hb, hp, Valid, List.map_cons, List.nodup_cons]
  cases l with
  | nil =>
    obtain rfl := nil_bits hr
    simp [Links]
  | cons f l =>
    obtain ⟨d, t, rfl, hd, -⟩ := cons_bits hr
    have he : anyF realizes (delimit b ++ (delimit d ++ t)) (arcs x) =
        i.2.1.any fun a => decide (ends a = (e.1, f.1) ∧ a.2.2 + f.2 = e.2) := by
      refine anyF_decode hE fun q a hq => ?_
      simp [realizes, read_entry hb, read_entry hd, read_arc hq, ends]
    simp only [live, Bool.false_eq_true, ite_false, he, List.any_eq_true, decide_eq_true_eq,
      Links, Link]
    tauto

private def checkPath (x w : Bits) : Bool :=
  let e := entry (firstFrame w)
  !w.isEmpty && decide (e.1 = (params x).2.1) && !decide (e.2 < (params x).1) &&
    scanList pathStep x w

private theorem checkPath_iff {x w : Bits} {i : Inst} {l : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    checkPath x w = true ↔ Certifies i l := by
  simp only [checkPath, Bool.and_eq_true, pathScan_iff hx hw, (input_fields hx).2.2]
  cases l with
  | nil => simp [nil_bits hw, Certifies]
  | cons e l =>
    obtain ⟨b, r, rfl, hb, -⟩ := cons_bits hw
    simp only [live, firstFrame_delimit, read_entry hb, Bool.not_false, true_and,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, and_assoc, Certifies]

/-! ### The verifier runs in polynomial time -/

private theorem polyInstance {X : Bits → Bits} (hX : IsPolyTime X) :
    IsPolyTime fun s => checkInstance (X s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hEq : IsPolyTime fun s => sameEnds (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F))
      (polyNatEq ((F.comp A).comp F) ((A.comp A).comp F))
  have b := A.comp F
  have ha : IsPolyTime arcStep :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (b.comp F) F) (polyNatLt ((b.comp A).comp F) F))
      (polyNotB (polyNatEq (b.comp F) ((b.comp A).comp F))))
      (polyNotB (polyNatEq ((b.comp A).comp A) (polyConst []))))
      (polyNotB (polyAnyF hEq b (A.comp A)))
  have n := hX.comp F
  have p := (hX.comp A).comp A
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyScanList ha n ((hX.comp A).comp F)) (polyNotB (polyNatEq (p.comp F) (polyConst []))))
    (polyNatLt ((p.comp A).comp F) n)) (polyNatLt ((p.comp A).comp A) n)

private theorem polyPath {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkPath (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hEq : IsPolyTime fun s => sameVertex (firstFrame s) (afterFrame s) :=
    polyNatEq (A.comp F) (F.comp F)
  have e := F.comp F
  have f := (F.comp A).comp F
  have hr : IsPolyTime fun s => realizes (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (A.comp F) (e.comp F))
      (polyNatEq ((A.comp A).comp F) (f.comp F)))
      (polyNatAdd ((A.comp A).comp A) (f.comp A) (e.comp A))
  have b := A.comp F
  have t := (((F.comp A).comp A).comp A).comp A
  have hstep : IsPolyTime pathStep :=
    combine Bool.and (polyNotB (polyAnyF hEq b (A.comp A)))
      (polyIteB ((A.comp A).comp polyIsEmpty)
        (combine Bool.and (polyNatEq (b.comp F) t) (polyNatEq (b.comp A) (polyConst [])))
        (polyAnyF hr A ((F.comp A).comp F)))
  have p := (hX.comp A).comp A
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (hW.comp polyIsEmpty))
    (polyNatEq ((hW.comp F).comp F) ((p.comp A).comp F)))
    (polyNotB (polyNatLt ((hW.comp F).comp A) (p.comp F)))) (polyScanList hstep hX hW)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Entry) q.2).isSome &&
    checkInstance q.1 && checkPath q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hTriple := polyDecodable_prod polyDecodable_nat hPair
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hTriple) hTriple)
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (hi _ hX) (polyDecodable_list hPair _ hW)) (polyInstance hX)) (polyPath hX hW)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic bound on the certificate -/

private theorem weight_bits {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    ∀ a ∈ i.2.1, a.2.2.size ≤ x.length := by
  have hsum : (i.2.1.map fun a => a.2.2.size).sum ≤ (arcs x).length := by
    refine sum_le_of_decode _ ?_ (input_fields hx).2.1
    intro b a hb
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hb
    obtain ⟨q, t, rfl, -, ht⟩ := decoded_pair_parts hr
    have hs := size_decodeNat_le t
    rw [Option.some.inj ht] at hs
    apply hs.trans
    simp only [List.length_append, length_delimit]
    omega
  intro a ha
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : Arc => b.2.2.size) ha)
  apply (h.trans hsum).trans
  unfold arcs
  have := length_frames (afterFrame x)
  have := length_frames x
  omega

-- Every vertex except the last starts a listed arc. Adding one arc increases the maximum
-- bit length of the two summands by at most one.
private theorem entry_bounds {i : Inst} {m : ℕ} (hb : ∀ a ∈ i.2.1, a.2.2.size ≤ m) :
    ∀ {l : List Entry}, Links i l → ∀ e ∈ l,
      e.1 ∈ i.2.2.2.2 :: i.2.1.map Prod.fst ∧ e.2.size ≤ m + l.length
  | [], _, _, h => by simp at h
  | [e], hl, g, hg => by
    rw [Links] at hl
    obtain rfl := List.mem_singleton.mp hg
    simp [hl.1, hl.2]
  | e :: f :: l, hl, g, hg => by
    rw [Links] at hl
    have ih := entry_bounds hb hl.2
    rcases List.mem_cons.mp hg with rfl | h
    · obtain ⟨a, ha, he, hs⟩ := hl.1
      refine ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, (Prod.mk.inj he).1⟩), ?_⟩
      have h₁ := Nat.size_le.mp ((hb a ha).trans (Nat.le_add_right m (f :: l).length))
      have h₂ := Nat.size_le.mp (ih f List.mem_cons_self).2
      rw [← hs, Nat.size_le, List.length_cons, ← Nat.add_assoc, pow_succ]
      omega
    · obtain ⟨hv, hs⟩ := ih g h
      exact ⟨hv, hs.trans (Nat.add_le_add_left (Nat.le_succ _) m)⟩

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    {l : List Entry} (h : Valid i l) : (bitEncode l).length ≤ 10 * (x.length + 1) ^ 2 := by
  have hb := entry_bounds (weight_bits hx) h.2
  have hsub : l.map Prod.fst ⊆ i.2.2.2.2 :: i.2.1.map Prod.fst := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact (hb e he).1
  have hl : l.length ≤ x.length + 1 := by
    have hlen := (h.1.subperm hsub).length_le
    simp only [List.length_map, List.length_cons] at hlen
    exact hlen.trans (Nat.succ_le_succ (decoded_middle_list_length_le hx))
  have hn : i.1.size ≤ x.length + 1 := by
    have hs := size_decodeNat_le (firstFrame x)
    rw [(input_fields hx).1] at hs
    have := length_frames x
    omega
  have he : ∀ e ∈ l, (bitEncode e).length ≤ 4 * x.length + 4 := by
    rintro ⟨u, d⟩ hmem
    obtain ⟨hu, hd⟩ := hb (u, d) hmem
    have hlt : u < i.1 := by
      dsimp only at hu
      rcases List.mem_cons.mp hu with hlast | hstart
      · exact hlast.symm ▸ hw.2.2.2.2
      · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hstart
        exact heq ▸ (hw.2.1 a ha).1
    have hs := (Nat.size_le_size hlt.le).trans hn
    change (delimit (bitEncode u) ++ bitEncode d).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hd
    omega
  apply (length_encode_list_le _ l he).trans
  apply (Nat.mul_le_mul_right _ hl).trans
  nlinarith

/-- **LONGEST DIRECTED PATH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestDirectedPath_mem_NP :
    longestDirectedPathDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [longestDirectedPathDec, hx, verify]
  | some i =>
    simp only [longestDirectedPathDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l, hl⟩ := complete hw hf
      refine ⟨bitEncode l, ?_, ?_⟩
      · have hv : Valid i l := by
          cases l with
          | nil => exact False.elim hl
          | cons e l => exact hl.2.2
        simpa using short hx hw hv
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          Bool.and_eq_true, checkInstance_iff hx, checkPath_iff hx (bitDecode_bitEncode l)]
        exact ⟨hw, hl⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, checkInstance_iff hx] at hv
      obtain ⟨⟨⟨-, hd⟩, hw⟩, hp⟩ := hv
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hd
      exact ⟨hw, sound hw ((checkPath_iff hx hl).mp hp)⟩

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
