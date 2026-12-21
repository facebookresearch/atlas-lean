/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Caterpillar arboricity at most two belongs to NP

The certificate contains an `n`-colouring (to validate the input graph with the GRAPH
COLORING verifier) and two lists of directed edges, one per forest. Every input edge must
appear in exactly one list, in either direction. Each directed edge carries the rank of
its source. Checking pairs of records suffices to enforce `SpineRanks`: ranks increase
along successive edges, each source has a unique record, and each target has at most one
positive-rank predecessor. Sinks can all be given a common rank above every recorded rank.
Only input edges are used to build the forests, so extraneous records cannot help.

The verifier scans framed lists and compares binary fields. In particular it never
iterates over all `n` vertices, since `n` may be exponentially large in the input length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (gcInst length_encode_list_le)

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Cert := List (ℕ × ℕ) × List Entry × List Entry

private def compatible (a b : Entry) : Bool :=
  (!decide (a.1 = b.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2))) &&
  (!decide (a.2.1 = b.1) || decide (a.2.2 < b.2.2)) &&
  (!decide (a.2.1 = b.2.1) || decide (a.2.2 = 0) || decide (b.2.2 = 0) || decide (a.1 = b.1))

private def valid (l : List Entry) : Bool := l.all fun a => l.all (compatible a)

private def matchesEdge (e : ℕ × ℕ) (a : Entry) : Bool :=
  (decide (e.1 = a.1) && decide (e.2 = a.2.1)) || (decide (e.2 = a.1) && decide (e.1 = a.2.1))

private def check (i : CaterpillarArboricityTwoInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 c.1 && valid c.2.1 && valid c.2.2 &&
    i.2.all fun e => c.2.1.any (matchesEdge e) != c.2.2.any (matchesEdge e)

private theorem compatible_iff (a b : Entry) : compatible a b = true ↔
    (a.1 = b.1 → a.2.1 = b.2.1 ∧ a.2.2 = b.2.2) ∧
    (a.2.1 = b.1 → a.2.2 < b.2.2) ∧
    (a.2.1 = b.2.1 → 0 < a.2.2 → 0 < b.2.2 → a.1 = b.1) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private def Arc (l : List Entry) (u v : ℕ) : Prop := ∃ d, (u, v, d) ∈ l

private theorem any_matches (l : List Entry) (u v : ℕ) :
    l.any (matchesEdge (u, v)) = true ↔ Arc l u v ∨ Arc l v u := by
  simp only [List.any_eq_true, matchesEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y, d⟩, hm, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact .inl ⟨d, hm⟩
    · exact .inr ⟨d, hm⟩
  · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
    · exact ⟨_, hd, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, hd, .inr ⟨rfl, rfl⟩⟩

private def part {n : ℕ} (G : SimpleGraph (Fin n)) (l : List Entry) :=
  G ⊓ SimpleGraph.fromRel (fun u v : Fin n => Arc l u v)

private theorem part_forest {n : ℕ} (G : SimpleGraph (Fin n)) {l : List Entry}
    (hl : valid l = true) : IsCaterpillarForest (part G l) := by
  classical
  simp only [valid, List.all_eq_true, compatible_iff] at hl
  let outgoing (u : ℕ) := ∃ d v, (u, v, d) ∈ l
  let m := l.toFinset.sup fun e => e.2.2
  let r (u : Fin n) := if h : outgoing u then h.choose else m + 1
  have src (u v : Fin n) (ha : Arc l u v) : (u.val, v.val, r u) ∈ l ∧ r u < r v := by
    obtain ⟨d, hd⟩ := ha
    have hu : outgoing u := ⟨d, v, hd⟩
    obtain ⟨w, hw⟩ := hu.choose_spec
    have hru : r u = d := by
      simp only [r, hu, dite_true]
      exact ((hl _ hw _ hd).1 rfl).2
    rw [hru]
    refine ⟨hd, ?_⟩
    unfold r
    split
    · next hv =>
      obtain ⟨z, hz⟩ := hv.choose_spec
      exact (hl _ hd _ hz).2.1 rfl
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Entry => e.2.2)
        (List.mem_toFinset.mpr hd))
  have either {u v : Fin n} (he : (part G l).Adj u v) : Arc l u v ∨ Arc l v u :=
    he.2.2
  have orient {u v : Fin n} (he : (part G l).Adj u v) (hlt : r u < r v) :
      (u.val, v.val, r u) ∈ l :=
    (src u v ((either he).resolve_right fun h => hlt.asymm (src v u h).2)).1
  suffices SpineRanks (part G l) r from this.isCaterpillarForest
  constructor
  · intro x y he
    exact (either he).elim (fun h => (src x y h).2.ne) (fun h => (src y x h).2.ne')
  · intro x y z hy hz hxy hxz
    exact Fin.ext (((hl _ (orient hy hxy) _ (orient hz hxz)).1 rfl).1)
  · intro x y z hy hz py pz hxy hxz
    exact Fin.ext ((hl _ (orient hy.symm hxy) _ (orient hz.symm hxz)).2.2 rfl py pz)

private theorem check_sound {n : ℕ} {es : List (ℕ × ℕ)} {c : Cert}
    (h : check (n, es) c = true) :
    WellFormed (n, es) ∧ CaterpillarArboricityTwoFeasible (n, es) := by
  obtain ⟨cs, l, k⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨hg, hl⟩, hk⟩, hall⟩ := h
  let G := Graph (n, es)
  have splitEdge (x y : Fin n) (he : G.Adj x y) :
      (part G l).Adj x y ↔ ¬(part G k).Adj x y := by
    have hne : l.any (matchesEdge (x.val, y.val)) ≠ k.any (matchesEdge (x.val, y.val)) := by
      rcases he.2 with hxy | hyx
      · exact hall _ hxy
      · have hswap (t : List Entry) : t.any (matchesEdge (x.val, y.val)) =
            t.any (matchesEdge (y.val, x.val)) := by
          rw [Bool.eq_iff_iff, any_matches, any_matches, or_comm]
        rw [hswap l, hswap k]
        exact hall _ hyx
    have hxy : x ≠ y := he.ne
    simp only [part, inf_adj, fromRel_adj, he, true_and, ← any_matches]
    cases h₁ : l.any (matchesEdge (x.val, y.val)) <;>
      cases h₂ : k.any (matchesEdge (x.val, y.val)) <;> simp_all
  refine ⟨(GraphColoring.Verification.sound hg).1, part G l, part G k, ?_, ?_,
    part_forest G hl, part_forest G hk⟩
  · apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x y he
    exact or_iff_not_imp_right.mpr (splitEdge x y he).mpr
  · exact SimpleGraph.disjoint_left.mpr fun x y he => (splitEdge x y he.1).mp he

/-- Orient the edges belonging to one forest by its ranks and record the lower rank.
The bound counts bits of `n`, not vertices. -/
private theorem entries {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {H : SimpleGraph (Fin n)} (hf : IsCaterpillarForest H) :
    ∃ l : List Entry, valid l = true ∧ (bitEncode l).length ≤ es.length * (10 * n.size + 5) ∧
      ∀ u v : Fin n, (u.val, v.val) ∈ es →
        (l.any (matchesEdge (u.val, v.val)) = true ↔ H.Adj u v) := by
  classical
  obtain ⟨r, hr, hb⟩ := hf.exists_spineRanks
  simp only [Nat.card_fin] at hb
  let U (e : {e // e ∈ es}) : Fin n := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let V (e : {e // e ∈ es}) : Fin n := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  let record (x y : Fin n) : Entry := (x.val, y.val, r x)
  let orient (x y : Fin n) := if r x < r y then record x y else record y x
  let l := (es.attach.filter fun e => decide (H.Adj (U e) (V e))).map fun e => orient (U e) (V e)
  have spec (t) (ht : t ∈ l) : ∃ x y, H.Adj x y ∧ r x < r y ∧ t = record x y := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hadj := of_decide_eq_true (List.mem_filter.mp he).2
    unfold orient
    split
    · next h => exact ⟨_, _, hadj, h, rfl⟩
    · next h => exact ⟨_, _, hadj.symm, lt_of_le_of_ne (le_of_not_gt h) (hr.ne hadj).symm, rfl⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [valid, List.all_eq_true, compatible_iff]
    intro s hs t ht
    obtain ⟨x, y, hxy, hlt, rfl⟩ := spec _ hs
    obtain ⟨u, v, huv, hlt', rfl⟩ := spec _ ht
    simp only [record, Fin.val_inj]
    constructor
    · rintro rfl
      exact ⟨hr.up hxy huv hlt hlt', rfl⟩
    constructor
    · rintro rfl
      exact hlt
    · rintro rfl px pu
      exact hr.down hxy.symm huv.symm px pu hlt hlt'
  · have hlen : l.length ≤ es.length := by
      simpa only [l, List.length_map, List.length_attach] using
        (List.length_filter_le (fun e => decide (H.Adj (U e) (V e))) es.attach)
    refine (length_encode_list_le l (B := 5 * n.size + 2) ?_).trans
      (Nat.mul_le_mul hlen (by omega))
    intro t ht
    obtain ⟨x, y, _, _, rfl⟩ := spec _ ht
    change (delimit (bitEncode x.val) ++ (delimit (bitEncode y.val) ++ bitEncode (r x))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size x.isLt.le
    have := Nat.size_le_size y.isLt.le
    have := Nat.size_le_size (hb x)
    omega
  · intro u v he
    constructor
    · intro h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp h
      obtain ⟨x, y, hadj, _, rfl⟩ := spec _ ht
      simp only [matchesEdge, record, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Fin.val_inj] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      let e : {e // e ∈ es} := ⟨(u.val, v.val), he⟩
      have hm : orient u v ∈ l := List.mem_map.mpr ⟨e, List.mem_filter.mpr
        ⟨List.mem_attach _ _, decide_eq_true hadj⟩, rfl⟩
      rw [any_matches]
      unfold orient at hm
      split at hm
      · exact Or.inl ⟨_, hm⟩
      · exact Or.inr ⟨_, hm⟩

private theorem check_complete {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : CaterpillarArboricityTwoFeasible (n, es)) :
    ∃ c : Cert, check (n, es) c = true ∧ (bitEncode c).length ≤ 80 * (x.length + 1) ^ 2 := by
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨cs, hc, hlen, hsmall⟩ := GraphColoring.Verification.complete hw hcol
  obtain ⟨H, K, hunion, hdisj, hH, hK⟩ := hf
  obtain ⟨l, hl, hll, hlE⟩ := entries hw hH
  obtain ⟨k, hk, hkl, hkE⟩ := entries hw hK
  refine ⟨(cs, l, k), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne]
    refine ⟨⟨⟨hc, hl⟩, hk⟩, ?_⟩
    rintro ⟨a, b⟩ he heq
    obtain ⟨ha, hb, hne, _⟩ := hw.2 _ he
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    have he' : (H ⊔ K).Adj u v := by
      rw [hunion]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    have hiff : H.Adj u v ↔ K.Adj u v := (hlE u v he).symm.trans
      ((iff_of_eq (congrArg (· = true) heq)).trans (hkE u v he))
    exact SimpleGraph.disjoint_left.mp hdisj u v (he'.elim id hiff.mpr) (he'.elim hiff.mp id)
  · have hes := decoded_snd_list_length_le hx
    have hn : n.size ≤ x.length + 1 := by
      obtain ⟨N, E, rfl, hN, _⟩ := decoded_pair_parts hx
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le N
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, Option.some.inj hN] at h
      rw [List.length_append, length_delimit]
      omega
    have hcs := GraphColoring.Verification.witness_length_le cs (2 * es.length) hsmall
    rw [hlen] at hcs
    have h₁ := Nat.mul_le_mul hes (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hn) 5)
    have h₂ : es.length * (6 * (2 * es.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    change (delimit (bitEncode cs) ++ (delimit (bitEncode l) ++ bitEncode k)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Polynomial-time implementation on raw fields -/

private def readEntry (t : List Bool) : Entry :=
  (decodeNat (firstFrame t), decodeNat (firstFrame (afterFrame t)),
    decodeNat (afterFrame (afterFrame t)))

private def compatibleRaw (s t : List Bool) := compatible (readEntry s) (readEntry t)

private def row (L s : List Bool) := allF compatibleRaw s L

private def validRaw (L : List Bool) := allF row L L

private def matchesRaw (e t : List Bool) :=
  matchesEdge (decodeNat (firstFrame e), decodeNat (afterFrame e)) (readEntry t)

private def splitRaw (pair e : List Bool) :=
  anyF matchesRaw e (firstFrame pair) != anyF matchesRaw e (afterFrame pair)

private def raw (x w : List Bool) :=
  GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (afterFrame x)) (firstFrame w) &&
    validRaw (firstFrame (afterFrame w)) && validRaw (afterFrame (afterFrame w)) &&
    allF splitRaw (afterFrame w) (afterFrame x)

private def verify (q : List Bool × List Bool) :=
  (bitDecode (α := CaterpillarArboricityTwoInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2

private theorem readEntry_eq {s : List Bool} {t : Entry} (h : bitDecode s = some t) :
    readEntry s = t := by
  obtain ⟨a, b, d⟩ := t
  obtain ⟨ha, hbd⟩ := decode_pair_fields h
  obtain ⟨hb, hd⟩ := decode_pair_fields hbd
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (Option.some.inj hd))

private theorem validRaw_eq {L : List Bool} {l : List Entry} (hl : bitDecode L = some l) :
    validRaw L = valid l := by
  refine allF_decode hl fun s a ha => ?_
  refine allF_decode hl fun t b hb => ?_
  rw [compatibleRaw, readEntry_eq ha, readEntry_eq hb]

private theorem matchesRaw_eq {L e : List Bool} {l : List Entry} {p : ℕ × ℕ}
    (hl : bitDecode L = some l) (he : bitDecode e = some p) :
    anyF matchesRaw e L = l.any (matchesEdge p) := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  refine anyF_decode hl fun s a ha => ?_
  simp only [matchesRaw, readEntry_eq ha, Option.some.inj hu, Option.some.inj hv]

private theorem verify_eq {x w : List Bool} {i : CaterpillarArboricityTwoInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es⟩ := i
  obtain ⟨cs, l, k⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hC, hLK⟩ := decode_pair_fields hw
  obtain ⟨hL, hK⟩ := decode_pair_fields hLK
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (afterFrame x)) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, check, validRaw_eq hL,
    validRaw_eq hK, GraphColoring.Verification.gcCheck, hgc, hC]
  congr 1
  refine allF_decode hE fun e p he => ?_
  rw [splitRaw, matchesRaw_eq hL he, matchesRaw_eq hK he]

private theorem polyValid {L : List Bool → List Bool} (hl : IsPolyTime L) :
    IsPolyTime fun s => validRaw (L s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp f
  have y := (f.comp a).comp f
  have d := (f.comp a).comp a
  have u := a.comp f
  have v := (a.comp a).comp f
  have e := (a.comp a).comp a
  have z := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have h : IsPolyTime fun s => compatibleRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq x u))
        (combine Bool.and (polyNatEq y v) (polyNatEq d e)))
      (combine Bool.or (polyNotB (polyNatEq y u)) (polyNatLt d e)))
      (combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatEq y v))
        (polyNatEq d z)) (polyNatEq e z)) (polyNatEq x u))
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := polyAllF h a f
  exact polyAllF hrow hl hl

private theorem polyRaw {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := hx.comp f
  have es := hx.comp a
  have c := hw.comp f
  have lk := hw.comp a
  have hd := StreamScan.polyDelimit
  have hgc := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (n.comp hd) (es.comp hd)) n) c).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hmatch : IsPolyTime fun s => matchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
        (polyNatEq (f.comp a) ((a.comp a).comp f)))
      (combine Bool.and (polyNatEq (f.comp a) (a.comp f))
        (polyNatEq (f.comp f) ((a.comp a).comp f)))
  have hsplit : IsPolyTime fun s => splitRaw (firstFrame s) (afterFrame s) :=
    combine (· != ·) (polyAnyF hmatch a (f.comp f)) (polyAnyF hmatch a (f.comp a))
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc (polyValid (lk.comp f)))
    (polyValid (lk.comp a))) (polyAllF hsplit lk es)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have he := polyDecodable_list hpair
  have hl := polyDecodable_list (polyDecodable_prod polyDecodable_nat hpair)
  have hi : PolyDecodable CaterpillarArboricityTwoInstance :=
    polyDecodable_prod polyDecodable_nat he
  have hc : PolyDecodable Cert := polyDecodable_prod he (polyDecodable_prod hl hl)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **CATERPILLAR ARBORICITY AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem caterpillarArboricityTwo_mem_NP :
    caterpillarArboricityTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CaterpillarArboricityTwoInstance) x with
  | none => simp [caterpillarArboricityTwoDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [caterpillarArboricityTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact check_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
