/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Sparse neighbourhood labels for ALL-K-SIMPLICIAL GRAPH RECOGNITION

Each edge carries two labels. For `(u, v)` the first labels `v` in the neighbourhood of `u`,
the second labels `u` in the neighbourhood of `v`. Thus even a binary vertex count much larger
than the edge list costs nothing in the certificate. Two lockstep scans compare every ordered
pair of incidences. A third scan looks for the edge required by a common centre and label.

The graph colouring verifier checks well-formedness using the edge list itself as the certificate
for the identity colouring. No normalisation of binary naturals is assumed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open GraphColoring.Verification (gcCheck ok)

private abbrev Pair := ℕ × ℕ
private abbrev Bits := List Bool

-- `false` selects the given orientation, `true` its reverse.
private def side (d : Bool) (p : Pair) : ℕ := if d then p.2 else p.1

-- For two directed incidences, matching centres and labels require a clique edge
-- unless both point to the same neighbour.
private def Compatible (es : List Pair) (p : Pair × Pair) (d t : Bool) (q : Pair × Pair) : Prop :=
  side d p.1 = side t q.1 → side d p.2 = side t q.2 → side (!d) p.1 ≠ side (!t) q.1 →
    (side (!d) p.1, side (!t) q.1) ∈ es ∨ (side (!t) q.1, side (!d) p.1) ∈ es

private def Rules (k : ℕ) (es cs : List Pair) : Prop :=
  es.length = cs.length ∧ ∀ p ∈ es.zip cs, ∀ d : Bool, side d p.2 < k ∧
    ∀ t, ∀ q ∈ es.zip cs, Compatible es p d t q

private theorem labels_of_rules {k n : ℕ} {es cs : List Pair} (h : Rules k es cs) :
    AllKSimplicialRecognitionFeasible k (n, es) := by
  intro v
  have row (a : {a : Fin n // (Graph (n, es)).Adj v a}) :
      ∃ p ∈ es.zip cs, ∃ d : Bool, side d p.1 = v.val ∧ side (!d) p.1 = a.val.val := by
    have hm : (es.zip cs).map Prod.fst = es := List.map_fst_zip h.1.le
    have lift {e : Pair} (he : e ∈ es) : ∃ p ∈ es.zip cs, p.1 = e :=
      List.mem_map.mp (by rwa [hm] : e ∈ (es.zip cs).map Prod.fst)
    rcases a.property.2 with ha | ha
    · obtain ⟨p, hp, he⟩ := lift ha
      exact ⟨p, hp, false, congrArg Prod.fst he, congrArg Prod.snd he⟩
    · obtain ⟨p, hp, he⟩ := lift ha
      exact ⟨p, hp, true, congrArg Prod.snd he, congrArg Prod.fst he⟩
  choose p hp d hv ha using row
  refine ⟨fun a => ⟨side (d a) (p a).2, (h.2 _ (hp a) (d a)).1⟩, ?_⟩
  intro a b hab hc
  have hne : a.val ≠ b.val := fun e => hab (Subtype.ext e)
  refine ⟨hne, ?_⟩
  have hr := (h.2 _ (hp a) (d a)).2 (d b) _ (hp b) ((hv a).trans (hv b).symm)
    (congrArg Fin.val hc)
  rw [ha a, ha b] at hr
  exact hr (fun e => hne (Fin.ext e))

private theorem rules_of_labels {k n : ℕ} {es : List Pair} (hw : WellFormed (n, es))
    (hf : AllKSimplicialRecognitionFeasible k (n, es)) : ∃ cs, Rules k es cs := by
  classical
  unfold AllKSimplicialRecognitionFeasible IsAllKSimplicial at hf
  choose c hc using hf
  let f (v a : ℕ) : ℕ :=
    if hv : v < n then if ha : a < n then
      if h : (Graph (n, es)).Adj ⟨v, hv⟩ ⟨a, ha⟩ then
        (c ⟨v, hv⟩ ⟨⟨a, ha⟩, h⟩).val else 0
    else 0 else 0
  let g (e : Pair) := (f e.1 e.2, f e.2 e.1)
  have incident (e : Pair) (he : e ∈ es) (d : Bool) :
      ∃ (v : Fin n) (a : {a : Fin n // (Graph (n, es)).Adj v a}),
        side d e = v.val ∧ side (!d) e = a.val.val ∧ side d (g e) = (c v a).val := by
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have h : (Graph (n, es)).Adj u v := ⟨fun eq => hne (congrArg Fin.val eq), Or.inl he⟩
    cases d
    · refine ⟨u, ⟨v, h⟩, rfl, rfl, ?_⟩
      simp [side, g, f, hu, hv, h, u, v]
    · refine ⟨v, ⟨u, h.symm⟩, rfl, rfl, ?_⟩
      simp [side, g, f, hu, hv, h.symm, u, v]
  refine ⟨es.map g, by simp, ?_⟩
  have hz : es.zip (es.map g) = es.map fun e => (e, g e) := by
    simpa using (List.zip_map' (f := id) (g := g) (l := es))
  rw [hz]
  intro p hp d
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨v, a, hv, ha, hca⟩ := incident e he d
  refine ⟨hca.symm ▸ (c v a).isLt, ?_⟩
  intro t q hq
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
  obtain ⟨u, b, hu, hb, hcb⟩ := incident e' he' t
  dsimp only [Compatible]
  rw [hv, hu, ha, hb, hca, hcb]
  intro hcenter heq hne
  obtain rfl := Fin.ext hcenter
  exact (hc v a b (fun eq => hne (congrArg (fun x => x.val.val) eq)) (Fin.ext heq)).2

-- In the identity colouring, the two colours recorded for each edge are its endpoints.
private theorem identity_ok (n : ℕ) (es : List Pair) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  open GraphColoring.Verification in
    constructor
    · exact fun h => (sound h).1
    · intro hw
      have hrec : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
        simpa using recs_map es id
      simp only [ok, hrec, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
        List.all_eq_true, allPairs_iff, List.pairwise_map]
      refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
      · intro r hr
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
        obtain ⟨hu, hv, hn, -⟩ := hw.2 e he
        exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hn, hn⟩
      · refine hw.1.imp_of_mem fun {a b} ha hb hn => (pairOk_iff ..).mpr ?_
        exact ⟨fun h => hn (Prod.ext h.1 h.2), fun h => (hw.2 a ha).2.2.2
          ((show b = (a.2, a.1) from Prod.ext h.2.symm h.1.symm) ▸ hb), id, id, id, id⟩

/-! ## The verifier on raw bits -/

private def both (f : Bool → Bool) : Bool := f false && f true

private theorem both_iff (f : Bool → Bool) : both f = true ↔ ∀ d, f d = true := by
  rw [both, Bool.and_eq_true, Bool.forall_bool]

private def fieldAt (d : Bool) (s : Bits) : Bits := if d then afterFrame s else firstFrame s

private theorem fieldAt_eq {s : Bits} {p : Pair} (h : bitDecode s = some p) (d : Bool) :
    decodeNat (fieldAt d s) = side d p := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  cases d
  · exact Option.some.inj hu
  · exact Option.some.inj hv

-- The key holds the two neighbours whose adjacency we need to test.
private def links (key e : Bits) : Bool :=
  let a := decodeNat (firstFrame key)
  let b := decodeNat (afterFrame key)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

private theorem links_iff {E : Bits} {es : List Pair} (he : bitDecode E = some es) (a b : Bits) :
    anyF links (delimit a ++ b) E = true ↔
      (decodeNat a, decodeNat b) ∈ es ∨ (decodeNat b, decodeNat a) ∈ es := by
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b) ∨
    e = (decodeNat b, decodeNat a))) he]
  · simp [List.any_eq_true, and_or_left, exists_or]
  · intro s e h
    have hs : decodeNat (firstFrame s) = e.1 := fieldAt_eq h false
    have ht : decodeNat (afterFrame s) = e.2 := fieldAt_eq h true
    simp [links, hs, ht, Prod.ext_iff]

-- `z` holds the outer edge and label pair followed by the full edge list.
private def compareRows (d t : Bool) (z e c : Bits) : Bool :=
  let p := firstFrame z
  let l := firstFrame (afterFrame z)
  let a := fieldAt (!d) p
  let b := fieldAt (!t) e
  !decide (decodeNat (fieldAt d p) = decodeNat (fieldAt t e)) ||
    !decide (decodeNat (fieldAt d l) = decodeNat (fieldAt t c)) ||
    decide (decodeNat a = decodeNat b) || anyF links (delimit a ++ b) (afterFrame (afterFrame z))

-- The outer context contains both lists, so the inner scan can restart at their heads.
private def checkRow (k : ℕ) (z e c : Bits) : Bool :=
  let E := firstFrame z
  let W := afterFrame z
  both fun d => decide (decodeNat (fieldAt d c) < decodeNat (encodeNat k)) &&
    both fun t => all2 (compareRows d t) (delimit e ++ (delimit c ++ E)) E W

private def verify (k : ℕ) (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := afterFrame q.1
  (bitDecode (α := AllKSimplicialRecognitionInstance) q.1).isSome &&
    (bitDecode (α := List Pair) q.2).isSome &&
    gcCheck (delimit N ++ (delimit E ++ N)) E &&
    all2 (checkRow k) (delimit E ++ q.2) E q.2

-- State a lockstep scan directly as a condition on the edge/label records.
private theorem rows_iff {E W z : Bits} {es cs : List Pair} (he : bitDecode E = some es)
    (hw : bitDecode W = some cs) {P : Bits → Bits → Bits → Bool} (R : Pair → Pair → Prop)
    (h : ∀ e c u v, bitDecode e = some u → bitDecode c = some v → (P z e c = true ↔ R u v)) :
    all2 P z E W = true ↔ es.length = cs.length ∧ ∀ p ∈ es.zip cs, R p.1 p.2 := by
  classical
  rw [all2_decode (Q := fun u v => decide (R u v)) he hw]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  · intro e c u v hu hv
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h e c u v hu hv]

private theorem scan_iff {E W : Bits} {es cs : List Pair} (he : bitDecode E = some es)
    (hw : bitDecode W = some cs) (k : ℕ) :
    all2 (checkRow k) (delimit E ++ W) E W = true ↔ Rules k es cs := by
  rw [rows_iff he hw (fun u v => ∀ d, side d v < k ∧ ∀ t, es.length = cs.length ∧
    ∀ q ∈ es.zip cs, Compatible es (u, v) d t q)]
  · unfold Rules
    apply and_congr_right
    intro hl
    simp only [hl, true_and]
  · intro e c u v hu hv
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit, both_iff, Bool.and_eq_true,
      decide_eq_true_eq, fieldAt_eq hv, decode_encodeNat]
    refine forall_congr' fun d => and_congr_right fun _ => forall_congr' fun t => ?_
    apply rows_iff he hw (fun a b => Compatible es (u, v) d t (a, b))
    intro f l a b ha hb
    simp only [compareRows, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, links_iff he,
      fieldAt_eq hu, fieldAt_eq hv, fieldAt_eq ha, fieldAt_eq hb, Compatible]
    tauto

private theorem verify_iff {x w : Bits} {n : ℕ} {es cs : List Pair}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some cs) (k : ℕ) :
    verify k (x, w) = true ↔ WellFormed (n, es) ∧ Rules k es cs := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, es, n) := by
    simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, gcCheck, hg, he,
    Bool.and_eq_true, identity_ok, scan_iff he hw]

/-! ## Polynomial time -/

private theorem polyFieldAt (d : Bool) {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => fieldAt d (f s) := by
  cases d
  · exact h.comp polyFirstFrame
  · exact h.comp polyAfterFrame

private theorem polyCompareRows (d t : Bool) :
    IsPolyTime fun s => compareRows d t (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hlinks : IsPolyTime fun s => links (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have a := polyFieldAt (!d) (F.comp F)
  have b := polyFieldAt (!t) (A.comp F)
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (polyNotB (polyNatEq (polyFieldAt d (F.comp F)) (polyFieldAt t (A.comp F))))
    (polyNotB (polyNatEq (polyFieldAt d ((F.comp A).comp F)) (polyFieldAt t (A.comp A)))))
    (polyNatEq a b)) (polyAnyF hlinks (polyPack a b) ((F.comp A).comp A))

private theorem polyCheckRow (k : ℕ) :
    IsPolyTime fun s => checkRow k (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have ctx := polyPack (A.comp F) (polyPack (A.comp A) (F.comp F))
  have inner (d t : Bool) := polyAll2 (polyCompareRows d t) ctx (F.comp F) (F.comp A)
  have direction (d : Bool) := combine Bool.and
    (polyNatLt (polyFieldAt d (A.comp A)) (polyConst (encodeNat k)))
    (combine Bool.and (inner d false) (inner d true))
  exact combine Bool.and (direction false) (direction true)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unframe
  have witness := polyAfterFrame.comp unframe
  have n := input.comp polyFirstFrame
  have edges := input.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have valid := combine Bool.and (polyDecodable_prod polyDecodable_nat pairs _ input)
    (pairs _ witness)
  have graph := (polyPair (polyPack n (polyPack edges n)) edges).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have labels := polyAll2 (polyCheckRow k) (polyPack edges witness) edges witness
  refine polyFromRaw (combine Bool.and (combine Bool.and valid graph) labels) ?_
  rintro ⟨x, w⟩
  change verify k (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

-- Membership does not need the lower bound on k from the NP-completeness statement.
private theorem membership (k : ℕ) : allKSimplicialRecognitionDec k ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * Polynomial.C (6 * k + 3), verify k, polyVerify k, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  constructor
  · intro h
    cases hx : bitDecode (α := AllKSimplicialRecognitionInstance) x with
    | none => simp [allKSimplicialRecognitionDec, hx] at h
    | some i =>
      obtain ⟨n, es⟩ := i
      simp only [allKSimplicialRecognitionDec, hx, decide_eq_true_eq] at h
      obtain ⟨cs, hc⟩ := rules_of_labels h.1 h.2
      refine ⟨bitEncode cs, ?_, (verify_iff hx (bitDecode_bitEncode cs) k).mpr ⟨h.1, hc⟩⟩
      apply (GraphColoring.Verification.witness_length_le cs k ?_).trans
      · rw [← hc.1]
        exact Nat.mul_le_mul_right _ (decoded_snd_list_length_le hx)
      · intro c hm
        have hm' : c ∈ (es.zip cs).map Prod.snd := by rwa [List.map_snd_zip hc.1.ge]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
        exact ⟨(hc.2 p hp false).1, (hc.2 p hp true).1⟩
  · rintro ⟨w, -, hv⟩
    have hd := hv
    simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hd
    obtain ⟨⟨⟨⟨⟨n, es⟩, hx⟩, ⟨cs, hw⟩⟩, -⟩, -⟩ := hd
    obtain ⟨hi, hc⟩ := (verify_iff hx hw k).mp hv
    simp only [allKSimplicialRecognitionDec, hx, decide_eq_true_eq]
    exact ⟨hi, labels_of_rules hc⟩

/-- **ALL-K-SIMPLICIAL GRAPH RECOGNITION belongs to NP for every fixed `K ≥ 3`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem allKSimplicialRecognition_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    allKSimplicialRecognitionDec k ∈ Cslib.Complexity.NP :=
  membership k

end MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition
