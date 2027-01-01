/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Tactic.Linarith

/-!
# 3-COLORABILITY OF LINE GRAPHS belongs to NP

The line graph condition is part of acceptance, not a promise. In addition to a certificate
for GRAPH COLORING with three colors, give each nonisolated vertex the two endpoints of its
edge in a root graph. Distinct vertices must have distinct unordered pairs, meeting exactly
when the vertices are adjacent. Unlisted vertices can use fresh disjoint edges.

Numbering just the endpoints in use takes at most `2n` labels. Only vertices in the edge list
need records, so even a binary vertex count much larger than the edge list causes no blowup.
The verifier uses nested scans of the encoded lists, without iterating up to the vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Representing vertices by edges -/

variable {n : ℕ} {α : Type} {G : SimpleGraph (Fin n)}

@[expose] public def Same (p q : α × α) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)

@[expose] public def Meet (p q : α × α) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

@[expose] public def Represents (G : SimpleGraph (Fin n)) (p : Fin n → α × α) : Prop :=
  (∀ v, (p v).1 ≠ (p v).2) ∧ ∀ u v, u ≠ v →
    ¬ Same (p u) (p v) ∧ (Meet (p u) (p v) ↔ G.Adj u v)

private theorem meet_iff (p q : α × α) :
    (∃ a, a ∈ s(p.1, p.2) ∧ a ∈ s(q.1, q.2)) ↔ Meet p q := by
  simp only [Sym2.mem_iff, Meet, or_and_right, exists_or, exists_eq_left]
  tauto

-- Discard unused root vertices and number the remaining ones by a finite initial segment.
private theorem renumber {p : Fin n → α × α} (hp : Represents G p) :
    ∃ k ≤ 2 * n, ∃ q : Fin n → Fin k × Fin k, Represents G q := by
  classical
  let f : Fin n × Bool → α := fun t => if t.2 then (p t.1).1 else (p t.1).2
  let e := Fintype.equivFin (Set.range f)
  let a (v : Fin n) : Set.range f := ⟨(p v).1, (v, true), rfl⟩
  let b (v : Fin n) : Set.range f := ⟨(p v).2, (v, false), rfl⟩
  refine ⟨_, ?_, fun v => (e (a v), e (b v)), ?_, ?_⟩
  · simpa [Nat.mul_comm] using Fintype.card_range_le f
  · intro v
    simpa only [ne_eq, e.injective.eq_iff, Subtype.ext_iff, a, b] using hp.1 v
  · intro u v huv
    simpa only [Same, Meet, e.injective.eq_iff, Subtype.ext_iff, a, b] using hp.2 u v huv

private theorem of_lineGraph (h : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ p : Fin n → ℕ × ℕ, Represents G p ∧ ∀ v, (p v).1 < 2 * n ∧ (p v).2 < 2 * n := by
  obtain ⟨m, H, ⟨e⟩⟩ := h
  choose p hp using fun v => Sym2.mk_surjective (e v).val
  have he (v) : s((p v).1, (p v).2) = (e v).val := hp v
  have hr : Represents G p := by
    constructor
    · intro v
      have hm := (e v).property
      rw [← he, SimpleGraph.mem_edgeSet] at hm
      exact hm.ne
    · intro u v huv
      have hne : e u ≠ e v := e.injective.ne huv
      constructor
      · intro hs
        apply hne
        apply Subtype.ext
        rw [← he, ← he, Sym2.eq_iff]
        exact hs
      · rw [← e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, and_iff_right hne,
          ← meet_iff, he, he]
  obtain ⟨k, hk, q, hq⟩ := renumber hr
  refine ⟨fun v => ((q v).1.val, (q v).2.val), ?_, fun v =>
    ⟨lt_of_lt_of_le (q v).1.isLt hk, lt_of_lt_of_le (q v).2.isLt hk⟩⟩
  simpa only [Represents, Same, Meet, ne_eq, Fin.ext_iff] using hq

public theorem to_lineGraph {p : Fin n → α × α} (hp : Represents G p) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  classical
  obtain ⟨k, -, q, hq⟩ := renumber hp
  let f (v : Fin n) := s((q v).1, (q v).2)
  let H := SimpleGraph.fromEdgeSet (Set.range f)
  have hm (v) : f v ∈ H.edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨v, rfl⟩, fun h => hq.1 v (Sym2.mk_isDiag_iff.mp h)⟩
  let g : Fin n → H.edgeSet := fun v => ⟨f v, hm v⟩
  have hi : Function.Injective g := by
    intro u v h
    by_contra huv
    exact (hq.2 u v huv).1 (Sym2.eq_iff.mp (congrArg Subtype.val h))
  have hs : Function.Surjective g := by
    rintro ⟨a, ha⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet] at ha
    obtain ⟨v, rfl⟩ := ha.1
    exact ⟨v, rfl⟩
  refine ⟨k, H, ⟨{ toEquiv := Equiv.ofBijective g ⟨hi, hs⟩, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change H.lineGraph.Adj (g u) (g v) ↔ G.Adj u v
  by_cases h : u = v
  · simp [h]
  rw [SimpleGraph.lineGraph_adj_iff_exists, and_iff_right (hi.ne h)]
  exact (meet_iff (q u) (q v)).trans (hq.2 u v h).2

/-! ### A sparse list of vertex records -/

private abbrev Row := ℕ × ℕ × ℕ

private def joins (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (u = e.1) && decide (v = e.2)) || (decide (u = e.2) && decide (v = e.1))

private def compatible (r s : Row) (adj : Bool) : Bool :=
  let aa := decide (r.2.1 = s.2.1)
  let ab := decide (r.2.1 = s.2.2)
  let ba := decide (r.2.2 = s.2.1)
  let bb := decide (r.2.2 = s.2.2)
  !decide (r.2.1 = r.2.2) && (decide (r.1 = s.1) ||
    (!((aa && bb) || (ab && ba)) && ((aa || ab || ba || bb) == adj)))

private def checkLine (E : List (ℕ × ℕ)) (C : List Row) : Bool :=
  E.all (fun e => C.any (fun r => decide (e.1 = r.1)) && C.any (fun r => decide (e.2 = r.1))) &&
    C.all fun r => C.all fun s => compatible r s (E.any (joins r.1 s.1))

private theorem compatible_iff (E : List (ℕ × ℕ)) (r s : Row) :
    compatible r s (E.any (joins r.1 s.1)) = true ↔ r.2.1 ≠ r.2.2 ∧
      (r.1 ≠ s.1 → ¬ Same r.2 s.2 ∧ (Meet r.2 s.2 ↔
        (r.1, s.1) ∈ E ∨ (s.1, r.1) ∈ E)) := by
  have h : E.any (joins r.1 s.1) = true ↔ (r.1, s.1) ∈ E ∨ (s.1, r.1) ∈ E := by
    simp only [List.any_eq_true, joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, h | h⟩
      · exact Or.inl ((Prod.ext h.1 h.2 : (r.1, s.1) = e).symm ▸ he)
      · exact Or.inr ((Prod.ext h.2 h.1 : (s.1, r.1) = e).symm ▸ he)
    · rintro (he | he)
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    Bool.eq_false_iff, decide_eq_true_eq, Same, Meet, ne_eq]
  rw [Bool.eq_iff_iff (a := _ || _), h]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  tauto

private theorem checkLine_sound {E : List (ℕ × ℕ)} {C : List Row} (hc : checkLine E C = true) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (GraphColoring.Graph (n, E, 3)) := by
  classical
  simp only [checkLine, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    compatible_iff] at hc
  let listed (v : Fin n) := ∃ p, (v.val, p) ∈ C
  have cover {u v : Fin n} (h : (u.val, v.val) ∈ E) : listed u ∧ listed v := by
    obtain ⟨⟨r, hr, hu⟩, ⟨s, hs, hv⟩⟩ := hc.1 _ h
    exact ⟨⟨r.2, by rw [show u.val = r.1 from hu]; exact hr⟩,
      ⟨s.2, by rw [show v.val = s.1 from hv]; exact hs⟩⟩
  have both {u v : Fin n} (h : (GraphColoring.Graph (n, E, 3)).Adj u v) : listed u ∧ listed v :=
    h.2.elim cover fun h' => (cover h').symm
  -- No consistency test between duplicate records is needed: choose just one per vertex.
  let p (v : Fin n) : (ℕ ⊕ Fin n × Bool) × (ℕ ⊕ Fin n × Bool) :=
    if h : listed v then (.inl h.choose.1, .inl h.choose.2)
    else (.inr (v, false), .inr (v, true))
  apply to_lineGraph (p := p)
  constructor
  · intro v
    by_cases hv : listed v
    · simpa [p, hv] using (hc.2 _ hv.choose_spec _ hv.choose_spec).1
    · simp [p, hv]
  · intro u v huv
    by_cases hu : listed u
    · by_cases hv : listed v
      · have h := (hc.2 _ hu.choose_spec _ hv.choose_spec).2 (Fin.val_ne_of_ne huv)
        change ¬ Same (p u) (p v) ∧ (Meet (p u) (p v) ↔
          u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E))
        simpa [p, hu, hv, Same, Meet, huv] using h
      · have h : ¬ (GraphColoring.Graph (n, E, 3)).Adj u v := fun ha => hv (both ha).2
        simp [p, hu, hv, Same, Meet, h]
    · have h : ¬ (GraphColoring.Graph (n, E, 3)).Adj u v := fun ha => hu (both ha).1
      by_cases hv : listed v <;> simp [p, hu, hv, Same, Meet, h, huv]

private theorem checkLine_complete {E : List (ℕ × ℕ)}
    (hw : WellFormed (n, E)) : ∃ C : List Row, checkLine E C = true ∧ C.length = 2 * E.length ∧
      ∀ r ∈ C, r.1 < n ∧ r.2.1 < 2 * n ∧ r.2.2 < 2 * n := by
  obtain ⟨p, hp, hb⟩ := of_lineGraph hw.2
  let ends (e : {e // e ∈ E}) : List (Fin n) :=
    [⟨e.val.1, (hw.1.2 _ e.property).1⟩, ⟨e.val.2, (hw.1.2 _ e.property).2.1⟩]
  let row (v : Fin n) : Row := (v.val, p v)
  let C := (E.attach.flatMap ends).map row
  have origin {r} (hr : r ∈ C) : ∃ v, row v = r := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨v, rfl⟩
  refine ⟨C, ?_, by simp [C, List.length_flatMap, ends, Nat.mul_comm], ?_⟩
  · simp only [checkLine, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      compatible_iff]
    constructor
    · intro e he
      let a : {e // e ∈ E} := ⟨e, he⟩
      have mem (v : Fin n) (hv : v ∈ ends a) : row v ∈ C :=
        List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, List.mem_attach _ _, hv⟩)
      exact ⟨⟨_, mem _ List.mem_cons_self, rfl⟩,
        ⟨_, mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩⟩
    · intro r hr s hs
      obtain ⟨u, rfl⟩ := origin hr
      obtain ⟨v, rfl⟩ := origin hs
      refine ⟨hp.1 u, fun h => ?_⟩
      have huv : u ≠ v := fun he => h (congrArg Fin.val he)
      exact ⟨(hp.2 u v huv).1, (hp.2 u v huv).2.trans (and_iff_right huv)⟩
  · intro r hr
    obtain ⟨v, rfl⟩ := origin hr
    exact ⟨v.isLt, hb v⟩

/-! ### Reading the vertex records on raw bit strings -/

private abbrev Bits := List Bool

private def unpackRow (r : Bits) : Row :=
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (afterFrame (afterFrame r)))

private def atVertex (v r : Bits) : Bool := decide (decodeNat v = (unpackRow r).1)

private def covered (w e : Bits) : Bool :=
  anyF atVertex (firstFrame e) w && anyF atVertex (afterFrame e) w

-- The context holds both vertex numbers.
private def joinsRaw (c e : Bits) : Bool :=
  joins (decodeNat (firstFrame c)) (decodeNat (afterFrame c))
    (decodeNat (firstFrame e), decodeNat (afterFrame e))

-- The context holds the edge list and the first row.
private def compareRaw (c s : Bits) : Bool :=
  let r := afterFrame c
  compatible (unpackRow r) (unpackRow s)
    (anyF joinsRaw (delimit (firstFrame r) ++ firstFrame s) (firstFrame c))

-- The context holds the edge list and the entire table of records.
private def rowRaw (c r : Bits) : Bool :=
  allF compareRaw (delimit (firstFrame c) ++ r) (afterFrame c)

private def lineRaw (es w : Bits) : Bool :=
  allF covered w es && allF rowRaw (delimit es ++ w) w

private theorem unpackRow_eq {r : Bits} {a : Row} (hr : bitDecode r = some a) :
    unpackRow r = a := by
  obtain ⟨hv, ht⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields ht
  exact Prod.ext (Option.some.inj hv) (Prod.ext (Option.some.inj ha) (Option.some.inj hb))

private theorem lineRaw_eq {es w : Bits} {E : List (ℕ × ℕ)} {C : List Row}
    (he : bitDecode es = some E) (hw : bitDecode w = some C) : lineRaw es w = checkLine E C := by
  have lookup (v : Bits) : anyF atVertex v w = C.any (fun r => decide (decodeNat v = r.1)) := by
    refine anyF_decode hw fun r a hr => ?_
    rw [atVertex, unpackRow_eq hr]
  unfold lineRaw checkLine
  congr 1
  · refine allF_decode he fun e a ha => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [covered, lookup, Option.some.inj hu, Option.some.inj hv]
  · refine allF_decode hw fun r a hr => ?_
    rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hw fun s b hs => ?_
    simp only [compareRaw, firstFrame_delimit, afterFrame_delimit, unpackRow_eq hr, unpackRow_eq hs]
    congr 1
    refine anyF_decode he fun e d hd => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hd
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Option.some.inj (decode_pair_fields hr).1,
      Option.some.inj (decode_pair_fields hs).1]

private theorem polyLineRaw {es w : Bits → Bits} (he : IsPolyTime es) (hw : IsPolyTime w) :
    IsPolyTime fun z => lineRaw (es z) (w z) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have vertex : IsPolyTime fun z => atVertex (firstFrame z) (afterFrame z) :=
    polyNatEq f (t.comp f)
  have edge : IsPolyTime fun z => covered (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyAnyF vertex (t.comp f) f) (polyAnyF vertex (t.comp t) f)
  have adj : IsPolyTime fun z => joinsRaw (firstFrame z) (afterFrame z) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (t.comp f)) (polyNatEq (f.comp t) (t.comp t)))
      (combine Bool.and (polyNatEq (f.comp f) (t.comp t)) (polyNatEq (f.comp t) (t.comp f)))
  have pair : IsPolyTime fun z => compareRaw (firstFrame z) (afterFrame z) := by
    have r := f.comp t
    have ra := (r.comp t).comp f
    have rb := (r.comp t).comp t
    have sa := (t.comp t).comp f
    have sb := (t.comp t).comp t
    have aa := polyNatEq ra sa
    have ab := polyNatEq ra sb
    have ba := polyNatEq rb sa
    have bb := polyNatEq rb sb
    have same := combine Bool.or (combine Bool.and aa bb) (combine Bool.and ab ba)
    have meet := combine Bool.or (combine Bool.or (combine Bool.or aa ab) ba) bb
    have joined := polyAnyF adj (polyPack (r.comp f) (t.comp f)) (f.comp f)
    exact combine Bool.and (polyNotB (polyNatEq ra rb))
      (combine Bool.or (polyNatEq (r.comp f) (t.comp f))
        (combine Bool.and (polyNotB same) (combine (· == ·) meet joined)))
  have row : IsPolyTime fun z => rowRaw (firstFrame z) (afterFrame z) :=
    polyAllF pair (polyPack (f.comp f) t) (f.comp t)
  exact combine Bool.and (polyAllF edge hw he) (polyAllF row (polyPack he hw) hw)

/-! ### The combined verifier and its witness bound -/

-- Keep the original payloads, even if noncanonical, and add the fixed color bound.
private def coloringInput (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (3 : ℕ))

private theorem coloringInput_decode {x : Bits} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E)) :
    bitDecode (coloringInput x) = some (n, E, (3 : ℕ)) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [coloringInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ThreeColorabilityLineGraphsInstance) q.1).isSome &&
    (bitDecode (α := List Row) (afterFrame q.2)).isSome &&
    lineRaw (afterFrame q.1) (afterFrame q.2) &&
    GraphColoring.Verification.gcCheck (coloringInput q.1) (firstFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have rows := w.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have input := polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have table := polyDecodable_list (polyDecodable_prod polyDecodable_nat pair)
  have addBound : IsPolyTime coloringInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst (bitEncode (3 : ℕ))))
  have color := (polyPair (x.comp addBound) (w.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (input _ x) (table _ rows))
    (polyLineRaw (x.comp polyAfterFrame) rows)) color
  refine polyFromRaw h fun ⟨a, b⟩ => ?_
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem table_length (C : List Row)
    (hb : ∀ r ∈ C, r.1 < n ∧ r.2.1 < 2 * n ∧ r.2.2 < 2 * n) :
    (bitEncode C).length ≤ C.length * (10 * n.size + 11) := by
  have h2 : (2 * n).size ≤ n.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self n
    omega
  induction C with
  | nil => exact Nat.zero_le _
  | cons r C ih =>
    obtain ⟨hv, ha, hb'⟩ := hb r List.mem_cons_self
    have hv' := Nat.size_le_size hv.le
    have ha' := Nat.size_le_size ha.le
    have hb'' := Nat.size_le_size hb'.le
    have ht := ih fun s hs => hb s (List.mem_cons_of_mem _ hs)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul]
    omega

/-- **3-COLORABILITY OF LINE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityLineGraphs_mem_NP :
    threeColorabilityLineGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 70 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThreeColorabilityLineGraphsInstance) x with
  | none => simp [threeColorabilityLineGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    simp only [threeColorabilityLineGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hok, hlen, hb⟩ := GraphColoring.Verification.complete hw.1 hf
      obtain ⟨C, hc, hl, ht⟩ := checkLine_complete hw
      refine ⟨delimit (bitEncode cs) ++ bitEncode C, ?_, ?_⟩
      · have hsize : n.size ≤ x.length + 1 := by
          rw [← show decodeNat (firstFrame x) = n from Option.some.inj hn,
            ← BinaryNatEncoding.length_encodeNat,
            ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
          have := length_frames x
          exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by omega)
        have hE := decoded_snd_list_length_le hx
        have hcs := GraphColoring.Verification.witness_length_le cs (2 * E.length) hb
        have hC := table_length C ht
        change cs.length = E.length at hlen
        rw [hlen] at hcs
        rw [hl] at hC
        have hc₁ := hcs.trans (Nat.mul_le_mul hE (show 6 * (2 * E.length) + 3 ≤
          12 * x.length + 3 by omega))
        have hc₂ := hC.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hE)
          (show 10 * n.size + 11 ≤ 10 * x.length + 21 by omega))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          Option.isSome_some, lineRaw_eq he (bitDecode_bitEncode C), hc,
          GraphColoring.Verification.gcCheck, coloringInput_decode hx, Bool.true_and]
        exact hok
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, GraphColoring.Verification.gcCheck,
        coloringInput_decode hx] at hv
      obtain ⟨⟨⟨-, hC⟩, hline⟩, hgc⟩ := hv
      obtain ⟨C, hd⟩ := Option.isSome_iff_exists.mp hC
      rw [lineRaw_eq he hd] at hline
      cases hcs : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [hcs] at hgc
      | some cs =>
        rw [hcs] at hgc
        obtain ⟨hw, hf⟩ := GraphColoring.Verification.sound (es := E) (n := n) (K := 3)
          (cs := cs) hgc
        exact ⟨⟨hw, checkLine_sound hline⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
