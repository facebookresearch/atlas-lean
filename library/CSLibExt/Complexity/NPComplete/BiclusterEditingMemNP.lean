/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BiclusterEditingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# BICLUSTER EDITING belongs to NP

The certificate lists edits. Deleting all edges always works, so a yes-instance needs at most
as many edits as input edges. Even with binary side sizes this gives a quadratic bit bound.

The verifier never enumerates a side. It tests whether every three-edge path in the edited graph
has adjacent endpoints, by looping over pairs of opposite edges in the union of the two lists.
This rectangle condition propagates along walks, so it suffices for every component to be a
biclique. On raw inputs we check distinctness both of the original edge frames and of their
values: two different binary payloads can denote the same natural number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### A local test for the connected-component condition -/

-- Source: derived here by induction on reachability, also used to count edits by row.
public theorem bicluster_iff_corners {p q : ℕ} (G : Finset (Fin p × Fin q)) :
    IsBiclusterGraph G ↔ ∀ u v s t, (u, v) ∈ G → (s, t) ∈ G → (s, v) ∈ G → (u, t) ∈ G := by
  have cross (u : Fin p) (v : Fin q) :
      (bipartiteGraph G).Adj (.inl u) (.inr v) ↔ (u, v) ∈ G := by
    simp [bipartiteGraph, SimpleGraph.fromRel_adj]
  constructor
  · intro h u v s t huv hst hsv
    exact h u t (((cross u v).mpr huv).reachable.trans
      (((cross s v).mpr hsv).symm.reachable.trans ((cross s t).mpr hst).reachable))
  · intro h u v hv
    -- Every neighbour of a reachable left vertex is also a neighbour of `u`.
    let P : Fin p ⊕ Fin q → Prop
      | .inl s => ∀ t, (s, t) ∈ G → (u, t) ∈ G
      | .inr t => (u, t) ∈ G
    have walk (z) (hz : (bipartiteGraph G).Reachable (.inl u) z) : P z := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hz
      induction hz with
      | refl => exact fun _ ht => ht
      | @tail a b _ hab ih =>
        cases a with
        | inl s =>
          cases b with
          | inl _ => simp [bipartiteGraph, SimpleGraph.fromRel_adj] at hab
          | inr t => exact ih t ((cross s t).mp hab)
        | inr r =>
          cases b with
          | inl s => exact fun t ht => h u r s t ih ht ((cross s r).mp hab.symm)
          | inr _ => simp [bipartiteGraph, SimpleGraph.fromRel_adj] at hab
    exact walk _ hv

private abbrev Pairs := List (ℕ × ℕ)

private def present (E F : Pairs) (a : ℕ × ℕ) : Prop :=
  a ∈ E ∧ a ∉ F ∨ a ∈ F ∧ a ∉ E

private def rectangles (E F : Pairs) : Prop :=
  ∀ a ∈ E ++ F, ∀ b ∈ E ++ F,
    present E F a → present E F b → present E F (b.1, a.2) → present E F (a.1, b.2)

private theorem rectangles_iff {p q k : ℕ} {E F : Pairs}
    (hb : ∀ a ∈ E ++ F, a.1 < p ∧ a.2 < q) :
    rectangles E F ↔ IsBiclusterGraph (symmDiff (edges (p, q, E, k)) (edges (p, q, F, 0))) := by
  rw [bicluster_iff_corners]
  simp only [edges, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  change rectangles E F ↔ ∀ (u : Fin p) (v : Fin q) (s : Fin p) (t : Fin q),
    present E F (u, v) → present E F (s, t) → present E F (s, v) → present E F (u, t)
  have mem {a} : present E F a → a ∈ E ++ F := by
    rintro (h | h)
    · exact List.mem_append_left _ h.1
    · exact List.mem_append_right _ h.1
  constructor
  · intro h u v s t ha hb'
    exact h _ (mem ha) _ (mem hb') ha hb'
  · intro h a ha b hb'
    exact h ⟨a.1, (hb a ha).1⟩ ⟨a.2, (hb a ha).2⟩ ⟨b.1, (hb b hb').1⟩ ⟨b.2, (hb b hb').2⟩

private theorem edges_card_le (p q : ℕ) (E : Pairs) (k : ℕ) :
    (edges (p, q, E, k)).card ≤ E.length := by
  refine le_trans ?_ (List.toFinset_card_le E)
  refine Finset.card_le_card_of_injOn (fun e => (e.1.val, e.2.val)) (fun e he => ?_) ?_
  · exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  · intro a _ b _ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- The input must be duplicate-free. The edits are interpreted as a set, but we charge for
all entries, so duplicates in the certificate cannot help. -/
private def passes (i : BiclusterEditingInstance) (F : Pairs) : Prop :=
  i.2.2.1.Nodup ∧ (∀ a ∈ i.2.2.1 ++ F, a.1 < i.1 ∧ a.2 < i.2.1) ∧
    F.length ≤ i.2.2.2 ∧ rectangles i.2.2.1 F

private theorem sound {i : BiclusterEditingInstance} {F : Pairs} (h : passes i F) :
    WellFormed i ∧ BiclusterEditingFeasible i := by
  obtain ⟨p, q, E, k⟩ := i
  obtain ⟨hnd, hb, hk, hr⟩ := h
  exact ⟨⟨hnd, fun a ha => hb a (List.mem_append_left _ ha)⟩, edges (p, q, F, 0),
    (edges_card_le p q F 0).trans hk, (rectangles_iff hb).mp hr⟩

private theorem complete {i : BiclusterEditingInstance} (hw : WellFormed i)
    (hf : BiclusterEditingFeasible i) : ∃ F, passes i F ∧ F.length ≤ i.2.2.1.length := by
  obtain ⟨p, q, E, k⟩ := i
  obtain ⟨hnd, hb⟩ := hw
  have small : ∃ S : Finset (Fin p × Fin q), S.card ≤ k ∧ S.card ≤ E.length ∧
      IsBiclusterGraph (symmDiff (edges (p, q, E, k)) S) := by
    by_cases h : E.length ≤ k
    · have he := edges_card_le p q E k
      refine ⟨edges (p, q, E, k), he.trans h, he, ?_⟩
      rw [Finset.symmDiff_eq_empty.mpr rfl, bicluster_iff_corners]
      simp
    · obtain ⟨S, hk, hs⟩ := hf
      exact ⟨S, hk, hk.trans (le_of_not_ge h), hs⟩
  obtain ⟨S, hk, hs, hg⟩ := small
  let F := S.toList.map fun a => (a.1.val, a.2.val)
  have hlen : F.length = S.card := by simp [F]
  have hb' : ∀ a ∈ E ++ F, a.1 < p ∧ a.2 < q := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hb a ha
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨b.1.isLt, b.2.isLt⟩
  refine ⟨F, ⟨hnd, hb', hlen.le.trans hk, (rectangles_iff (k := k) hb').mpr ?_⟩, hlen.le.trans hs⟩
  have he : edges (p, q, F, 0) = S := by
    ext ⟨u, v⟩
    simp [edges, F, Fin.ext_iff.symm]
  rwa [he]

/-! ### Checking the raw frames -/

private abbrev Bits := List Bool

private def value (a : Bits) : ℕ × ℕ := (decodeNat (firstFrame a), decodeNat (afterFrame a))

private theorem payloads {e : Bits} {E : Pairs} (he : bitDecode e = some E) :
    ∃ bs, undelimitBlocks e = some bs ∧ bs.map value = E := by
  change (undelimitBlocks e).bind (List.mapM bitDecode) = some E at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  refine ⟨bs, hb, ?_⟩
  have hrel := List.mapM_eq_some_iff_forall₂.mp hm
  clear he hb hm
  induction hrel with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    exact congrArg₂ List.cons (Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)) ih

-- Appending a most-significant one makes the decoder injective on payloads.
private theorem marked_eq (a b : Bits) :
    decodeNat (a ++ [true]) = decodeNat (b ++ [true]) ↔ a = b := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have he := congrArg encodeNat h
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] at he
  simpa [Cslib.Complexity.FramedCNF.normalizeNat] using he

private def consistent (a b : Bits) : Bool :=
  !decide (value a = value b) || decide (decodeNat (a ++ [true]) = decodeNat (b ++ [true]))

private def distinctEdges (e : Bits) : Bool :=
  FrameCount.countCheck false e [true, true] && allF (fun c a => allF consistent a c) e e

private theorem distinctEdges_iff {e : Bits} {bs : List Bits} (h : undelimitBlocks e = some bs) :
    distinctEdges e = true ↔ (bs.map value).Nodup := by
  have hn : FrameCount.countCheck false e [true, true] = true ↔ bs.Nodup := by
    simp only [FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq, List.length_cons,
      List.length_nil, decide_eq_false_iff_not, List.nodup_iff_count_le_one]
    refine ⟨fun hc a => ?_, fun hc a _ => by have := hc a; omega⟩
    by_cases ha : a ∈ bs
    · have := hc a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      decide
  rw [distinctEdges, Bool.and_eq_true, hn]
  simp only [allF, h, List.all_eq_true, consistent, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, marked_eq, ← imp_iff_not_or]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi,
    fun hd => ⟨List.Nodup.of_map _ hd, fun _ ha _ hb => List.inj_on_of_nodup_map hd ha hb⟩⟩

-- `c` packs the input edges and the edits. The loops range over both lists.
private def both (P : Bits → Bits → Bool) (k c : Bits) : Bool :=
  allF P k (firstFrame c) && allF P k (afterFrame c)

private def bounded (sizes a : Bits) : Bool :=
  decide ((value a).1 < (value sizes).1) && decide ((value a).2 < (value sizes).2)

private def listed (a b : Bits) : Bool := decide (value a = value b)

private def edited (c a : Bits) : Bool :=
  let l := anyF listed a (firstFrame c)
  let r := anyF listed a (afterFrame c)
  (l && !r) || (r && !l)

private def corner (k b : Bits) : Bool :=
  let c := firstFrame k
  let a := afterFrame k
  !edited c a || (!edited c b || (!edited c (delimit (firstFrame b) ++ afterFrame a) ||
    edited c (delimit (firstFrame a) ++ afterFrame b)))

private def row (c a : Bits) : Bool := both corner (delimit c ++ a) c

private def check (x f : Bits) : Bool :=
  let r := afterFrame (afterFrame x)
  let e := firstFrame r
  let c := delimit e ++ f
  distinctEdges e && (both bounded (delimit (firstFrame x) ++ firstFrame (afterFrame x)) c &&
    (!frameLt (afterFrame r) f && both row c c))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := BiclusterEditingInstance) z.1).isSome &&
    ((bitDecode (α := Pairs) z.2).isSome && check z.1 z.2)

private theorem both_iff {e f : Bits} {es fs : List Bits}
    (he : undelimitBlocks e = some es) (hf : undelimitBlocks f = some fs)
    (P : Bits → Bits → Bool) (k : Bits) :
    both P k (delimit e ++ f) = true ↔ ∀ a ∈ es ++ fs, P k a = true := by
  simp only [both, firstFrame_delimit, afterFrame_delimit, allF, he, hf, ← List.all_append,
    List.all_eq_true]

private theorem edited_iff {e f : Bits} {es fs : List Bits}
    (he : undelimitBlocks e = some es) (hf : undelimitBlocks f = some fs) (a : Bits) :
    edited (delimit e ++ f) a = true ↔ present (es.map value) (fs.map value) (value a) := by
  have mem (xs : List Bits) : xs.any (listed a) = true ↔ value a ∈ xs.map value := by
    simp only [List.any_eq_true, listed, decide_eq_true_eq, List.mem_map]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  simp only [edited, firstFrame_delimit, afterFrame_delimit, anyF, he, hf, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, mem, present]

private theorem check_iff {x f : Bits} {i : BiclusterEditingInstance} {F : Pairs}
    (hx : bitDecode x = some i) (hF : bitDecode f = some F) : check x f = true ↔ passes i F := by
  obtain ⟨p, q, E, k⟩ := i
  obtain ⟨hp, hr⟩ := decode_pair_fields hx
  obtain ⟨hq, hr'⟩ := decode_pair_fields hr
  obtain ⟨hE, hk⟩ := decode_pair_fields hr'
  obtain ⟨es, he, rfl⟩ := payloads hE
  obtain ⟨fs, hf, rfl⟩ := payloads hF
  have ep : decodeNat (firstFrame x) = p := Option.some.inj hp
  have eq : decodeNat (firstFrame (afterFrame x)) = q := Option.some.inj hq
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  simp only [check, Bool.and_eq_true, distinctEdges_iff he, both_iff he hf, bounded,
    Bool.not_eq_true', frameLt_decode hF, ek, not_lt, decide_eq_true_eq,
    row, corner, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, ← Bool.not_eq_true,
    edited_iff he hf, ← imp_iff_not_or, passes, rectangles, ← List.map_append, List.forall_mem_map]
  simp only [value, firstFrame_delimit, afterFrame_delimit, ep, eq]

/-! ### Polynomial running time -/

private theorem polyListed : IsPolyTime fun s => listed (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h := combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
    (polyNatEq (hF.comp hA) (hA.comp hA))
  simpa only [listed, value, Prod.mk.injEq, Bool.decide_and, Function.comp_apply] using h

private theorem polyDistinct {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun s => distinctEdges (e s) := by
  have hMark := polyConst [true]
  have hCons : IsPolyTime fun s => consistent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB polyListed) (polyNatEq (StreamScan.polyAppend polyFirstFrame hMark)
      (StreamScan.polyAppend polyAfterFrame hMark))
  have hCount := (StreamScan.polyPair he (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and hCount (polyAllF (P := fun c a => allF consistent a c)
    (polyAllF hCons polyAfterFrame polyFirstFrame) he he)

private theorem polyBoth {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {k c : Bits → Bits} (hk : IsPolyTime k) (hc : IsPolyTime c) :
    IsPolyTime fun s => both P (k s) (c s) :=
  combine Bool.and (polyAllF hP hk (hc.comp polyFirstFrame))
    (polyAllF hP hk (hc.comp polyAfterFrame))

private theorem polyEdited {c a : Bits → Bits} (hc : IsPolyTime c) (ha : IsPolyTime a) :
    IsPolyTime fun s => edited (c s) (a s) := by
  have hl := polyAnyF polyListed ha (hc.comp polyFirstFrame)
  have hr := polyAnyF polyListed ha (hc.comp polyAfterFrame)
  exact combine Bool.or (combine Bool.and hl (polyNotB hr)) (combine Bool.and hr (polyNotB hl))

private theorem polyCheck {x f : Bits → Bits} (hx : IsPolyTime x) (hf : IsPolyTime f) :
    IsPolyTime fun s => check (x s) (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC := hF.comp hF
  have ha := hF.comp hA
  have hCorner : IsPolyTime fun s => corner (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyEdited hC ha)) (combine Bool.or (polyNotB (polyEdited hC hA))
      (combine Bool.or (polyNotB (polyEdited hC (polyPack (hA.comp hF) (ha.comp hA))))
        (polyEdited hC (polyPack (ha.comp hF) (hA.comp hA)))))
  have hRow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyBoth hCorner (polyPack hF hA) hF
  have hBound : IsPolyTime fun s => bounded (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hC) (polyNatLt (hA.comp hA) ha)
  have hr := (hx.comp hA).comp hA
  have he := hr.comp hF
  have hc := polyPack he hf
  exact combine Bool.and (polyDistinct he) (combine Bool.and
    (polyBoth hBound (polyPack (hx.comp hF) ((hx.comp hA).comp hF)) hc)
    (combine Bool.and (polyNotB (polyFrameLt (hr.comp hA) hf)) (polyBoth hRow hc hc)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hf := polyAfterFrame.comp hu
  have hp : PolyDecodable Pairs := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable BiclusterEditingInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat))
  have h := combine Bool.and (hi _ hx) (combine Bool.and (hp _ hf) (polyCheck hx hf))
  refine polyFromRaw h ?_
  rintro ⟨x, f⟩
  have enc : bitEncode (x, f) = delimit (bitEncode x) ++ bitEncode f := rfl
  simp only [verify, enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### The certificate bound and NP membership -/

private theorem short {x : Bits} {i : BiclusterEditingInstance} {F : Pairs}
    (hx : bitDecode x = some i) (h : passes i F) (hn : F.length ≤ i.2.2.1.length) :
    (bitEncode F).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨p, q, E, k⟩ := i
  obtain ⟨bp, r, hx', hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨bq, t, hr', hq, ht⟩ := decoded_pair_parts hr
  have hl : F.length ≤ t.length := hn.trans (decoded_fst_list_length_le ht)
  have hlen := congrArg List.length hx'
  rw [hr', List.length_append, List.length_append, length_delimit, length_delimit] at hlen
  have hbp := Cslib.Complexity.FramedCNF.length_normalizeNat_le bp
  have hbq := Cslib.Complexity.FramedCNF.length_normalizeNat_le bq
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    (Option.some.inj hp : decodeNat bp = p)] at hbp
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    (Option.some.inj hq : decodeNat bq = q)] at hbq
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine le_trans (List.sum_le_length_nsmul _ (6 * x.length + 9) ?_) ?_
  · intro n hn'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn'
    have hb : a.1 < p ∧ a.2 < q := h.2.1 a (List.mem_append_right _ ha)
    have := Nat.size_le_size hb.1.le
    have := Nat.size_le_size hb.2.le
    omega
  · rw [List.length_map, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (show F.length ≤ x.length by omega)).trans ?_
    nlinarith

/-- **BICLUSTER EDITING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem biclusterEditing_mem_NP :
    biclusterEditingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BiclusterEditingInstance) x with
  | none => simp [biclusterEditingDec, hx, verify]
  | some i =>
    simp only [biclusterEditingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, h, hn⟩ := complete hw hf
      refine ⟨bitEncode F, by simpa using short hx h hn, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode F)).mpr h
    · rintro ⟨f, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hv.2.1
      exact sound ((check_iff hx hF).mp hv.2.2)

end MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
