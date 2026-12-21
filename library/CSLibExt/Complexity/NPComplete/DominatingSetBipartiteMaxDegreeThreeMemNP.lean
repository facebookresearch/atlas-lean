/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET on bipartite graphs of maximum degree three belongs to NP

The vertex count is binary, so even a smallest dominating set may be exponentially large:
think of an edgeless graph. Instead the certificate lists the vertices *outside* a dominating
set of size exactly `K`. Each of these vertices occurs in an edge. Two endpoint lists, checked
against the input, let us count degrees by multiplicity. The sparse GRAPH COLORING verifier
checks the edge format and a two-colouring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

open DominatingSet MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ## Counting degrees and certifying the complement -/

private def arcs (es : Edges) : Edges := es ++ es.map Prod.swap

private theorem mem_arcs {es : Edges} {a b : ℕ} :
    (a, b) ∈ arcs es ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp [arcs]

private theorem arc_spec {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {a b : ℕ} (h : (a, b) ∈ arcs i.2.1) : a < i.1 ∧ b < i.1 ∧ a ≠ b := by
  rcases mem_arcs.mp h with he | he
  · obtain ⟨ha, hb, hab, -⟩ := hw.2 _ he
    exact ⟨ha, hb, hab⟩
  · obtain ⟨hb, ha, hba, -⟩ := hw.2 _ he
    exact ⟨ha, hb, Ne.symm hba⟩

open Classical in
private theorem degree_count {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (v : Fin i.1) : (Graph i).degree v = ((arcs i.2.1).map Prod.fst).count v.val := by
  have hnd : (arcs i.2.1).Nodup := by
    refine List.nodup_append.mpr ⟨hw.1, hw.1.map Prod.swap_injective, ?_⟩
    intro e he f hf h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    subst e
    exact (hw.2 _ hp).2.2.2 he
  rw [← SimpleGraph.card_neighborFinset_eq_degree, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun u _ => (v.val, u.val)) ?_ ?_ ?_
  · intro u hu
    have h := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_arcs.mpr h.2, by simp⟩)
  · exact fun _ _ _ _ he => Fin.ext (Prod.mk.inj he).2
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    change (a == v.val) = true at ha
    have : a = v.val := by simpa using ha
    subst a
    obtain ⟨-, hb, hne⟩ := arc_spec hw he
    exact ⟨⟨b, hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), mem_arcs.mp he⟩, rfl⟩

private def endpoints (es : Edges) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

private theorem endpoints_eq (es : Edges) : endpoints es = (arcs es).map Prod.fst := by
  simp [arcs, endpoints, Function.comp_def]

open Classical in
private theorem degree_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i) :
    (∀ v, (Graph i).degree v ≤ 3) ↔ ∀ a, (endpoints i.2.1).count a ≤ 3 := by
  rw [endpoints_eq]
  constructor
  · intro hd a
    by_cases h : a ∈ (arcs i.2.1).map Prod.fst
    · obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp h
      exact (degree_count hw ⟨a, (arc_spec hw he).1⟩) ▸ hd ⟨a, (arc_spec hw he).1⟩
    · simp [List.count_eq_zero_of_not_mem h]
  · intro h v
    rw [degree_count hw]
    exact h _

/-- Every excluded vertex has an edge crossing out of the excluded list. -/
private def Crosses (es : Edges) (d : List ℕ) : Prop :=
  ∀ a ∈ d, ∃ b ∉ d, (a, b) ∈ arcs es

private theorem complement_sound {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {d : List ℕ} (hd : d.Nodup) (hc : Crosses i.2.1 d) (hk : i.2.2 + d.length = i.1) :
    DominatingSetFeasible i := by
  let t := Finset.univ.filter fun v : Fin i.1 => v.val ∈ d
  have ht (v : Fin i.1) : v ∈ t ↔ v.val ∈ d := by simp [t]
  have hcard : t.card = d.toFinset.card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => List.mem_toFinset.mpr ((ht v).mp hv))
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro a ha
    have ha' := List.mem_toFinset.mp ha
    obtain ⟨b, -, he⟩ := hc a ha'
    exact ⟨⟨a, (arc_spec hw he).1⟩, (ht _).mpr ha', rfl⟩
  refine ⟨tᶜ, ?_, fun v => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hcard, List.toFinset_card_of_nodup hd]
    omega
  · rw [Finset.mem_compl, ht]
    by_cases hv : v.val ∈ d
    · obtain ⟨b, hb, he⟩ := hc _ hv
      obtain ⟨-, hlt, hne⟩ := arc_spec hw he
      exact Or.inr ⟨⟨b, hlt⟩, Finset.mem_compl.mpr (mt (ht _).mp hb),
        SimpleGraph.Adj.symm (G := Graph i) (u := v) (v := ⟨b, hlt⟩)
          ⟨fun h => hne (congrArg Fin.val h), mem_arcs.mp he⟩⟩
    · exact Or.inl hv

private theorem complement_complete {i : DominatingSetInstance} (hk : i.2.2 ≤ i.1)
    (hf : DominatingSetFeasible i) :
    ∃ d : List ℕ, d.Nodup ∧ Crosses i.2.1 d ∧ i.2.2 + d.length = i.1 := by
  obtain ⟨s, hs, hdom⟩ := hf
  have hle : i.1 - i.2.2 ≤ sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨t.toList.map Fin.val, t.nodup_toList.map Fin.val_injective, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    have hvs := Finset.mem_compl.mp (ht (Finset.mem_toList.mp hv))
    obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left hvs
    refine ⟨u.val, ?_, mem_arcs.mpr hadj.symm.2⟩
    intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have : w = u := Fin.ext he
    subst w
    exact Finset.mem_compl.mp (ht (Finset.mem_toList.mp hw)) hu
  · rw [List.length_map, Finset.length_toList, hcard]
    omega

/-! ## Tests on framed lists -/

-- FrameCount compares payloads literally. Re-emit each numeral with its implicit high bit,
-- if any, before counting, so different encodings of the same vertex count together.
private def reframe : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun last => if last = some false then [true, true, false]
    else [false])

private theorem reframe_eq {x : Bits} {l : List ℕ} (hx : bitDecode x = some l) :
    reframe x = bitEncode l := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [blocks_decode_sound hp, encode_decoded_nat_blocks]
  clear hp hx
  induction ps with
  | nil => simp [reframe]
  | cons p ps ih =>
    have step : ∀ r : Bits, p.flatMap (fun b => [true, b]) ++ delimit r = delimit (p ++ r) := by
      intro r
      induction p with
      | nil => rfl
      | cons b p h => simp [delimit, h]
    unfold reframe at ih ⊢
    simp only [List.map_cons, List.flatten_cons, blocks_frame, List.nil_append, ih]
    congr 1
    unfold normalizeNat
    split
    · exact step [true]
    · simpa only [List.append_nil, delimit] using step []

private theorem count_bound (l : List ℕ) (m : ℕ) :
    countCheck false (bitEncode l) (List.replicate (m + 1) false) = true ↔
      ∀ a, l.count a ≤ m := by
  change countCheck false ((l.map encodeNat).map delimit).flatten _ = true ↔ _
  have hi : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map,
    List.length_replicate, beq_iff_eq, decide_eq_false_iff_not, forall_exists_index, and_imp]
  constructor
  · intro h a
    by_cases ha : a ∈ l
    · have hb := h _ a ha rfl
      rw [List.count_map_of_injective l _ hi] at hb
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · rintro h _ a _ rfl
    rw [List.count_map_of_injective l _ hi]
    exact not_le.mpr (Nat.lt_succ_of_le (h a))

-- Verify both endpoint columns position by position against the original edge list.
private def column (field : Bits → Bits) (_ e a : Bits) : Bool :=
  decide (decodeNat (field e) = decodeNat a)

private theorem column_iff {e u : Bits} {es : Edges} {us : List ℕ}
    (he : bitDecode e = some es) (hu : bitDecode u = some us)
    (field : Bits → Bits) (f : ℕ × ℕ → ℕ)
    (hf : ∀ p a, bitDecode p = some a → decodeNat (field p) = f a) :
    all2 (column field) [] e u = true ↔ us = es.map f := by
  rw [all2_decode (Q := fun a b => decide (f a = b)) he hu (by
    intro p q a b hp hq
    simp only [column, hf p a hp, Option.some.inj hq])]
  clear he hu
  induction es generalizing us with
  | nil => cases us <;> simp
  | cons a es ih =>
    cases us with
    | nil => simp
    | cons b us =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
      rw [List.length_cons, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq,
        ← ih]
      tauto

-- For each excluded vertex, find one edge with its other endpoint outside the list.
private def sameVertex (v a : Bits) : Bool := decide (decodeNat v = decodeNat a)

private def exitsAt (c e : Bits) : Bool :=
  sameVertex (firstFrame c) (firstFrame e) && !anyF sameVertex (afterFrame e) (afterFrame c) ||
  sameVertex (firstFrame c) (afterFrame e) && !anyF sameVertex (firstFrame e) (afterFrame c)

private def hasExit (c a : Bits) : Bool :=
  anyF exitsAt (delimit a ++ afterFrame c) (firstFrame c)

private theorem exits_iff {e d : Bits} {es : Edges} {ds : List ℕ}
    (he : bitDecode e = some es) (hd : bitDecode d = some ds) :
    allF hasExit (delimit e ++ d) d = true ↔ Crosses es ds := by
  have mem (v : Bits) : anyF sameVertex v d = decide (decodeNat v ∈ ds) := by
    rw [anyF_decode (Q := fun a => decide (decodeNat v = a)) hd (by
      intro b a hb
      simp only [sameVertex, Option.some.inj hb])]
    rw [Bool.eq_iff_iff]
    simp
  let test (a : ℕ) (p : ℕ × ℕ) :=
    decide (a = p.1) && !decide (p.2 ∈ ds) || decide (a = p.2) && !decide (p.1 ∈ ds)
  rw [allF_decode (Q := fun a => es.any (test a)) hd (by
    intro b a hb
    rw [hasExit, afterFrame_delimit, firstFrame_delimit]
    refine anyF_decode he fun p q hp => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp only [exitsAt, firstFrame_delimit, afterFrame_delimit, mem, sameVertex,
      Option.some.inj hb, Option.some.inj h₁, Option.some.inj h₂, test])]
  simp only [List.all_eq_true, List.any_eq_true, test, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Crosses, mem_arcs]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨⟨u, v⟩, h, ⟨rfl, hv⟩ | ⟨rfl, hu⟩⟩
    · exact ⟨v, hv, Or.inl h⟩
    · exact ⟨u, hu, Or.inr h⟩
  · rintro ⟨b, hb, h | h⟩
    · exact ⟨(a, b), h, Or.inl ⟨rfl, hb⟩⟩
    · exact ⟨(b, a), h, Or.inr ⟨rfl, hb⟩⟩

-- Compare K + |d| with n without writing either n or K in unary. Each frame contributes
-- one unit to the SUBSET-SUM input and one selection bit to its mask.
private def budget (n k d : Bits) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat n) ++ (delimit (normalizeNat k) ++
    marks (delimit (encodeNat 1)) d)) ([true] ++ marks [true] d)

private theorem budget_iff (n k : Bits) {d : Bits} {ds : List ℕ} (hd : bitDecode d = some ds) :
    budget n k d = true ↔ decodeNat k + ds.length = decodeNat n := by
  rw [decode_list_nat] at hd
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hd
  rw [budget, blocks_decode_sound hp, marks_frames, marks_frames, List.length_map,
    List.flatten_replicate_singleton, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode]
  have h := SSVerify.ssCheck_encode (decodeNat k :: List.replicate ps.length 1) (decodeNat n)
    (true :: List.replicate ps.length true)
  have pick (m : ℕ) :
      (SSVerify.pick (List.replicate m 1) (List.replicate m true)).sum = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, SSVerify.pick, ih, Nat.add_comm]
  simpa only [encodeSS, List.flatMap_cons, List.flatMap_replicate, SSVerify.pick,
    List.headD_cons, ↓reduceIte, List.tail_cons, List.sum_cons, pick, List.cons_append,
    List.nil_append] using h

/-! ## The verifier -/

private abbrev Certificate := Edges × List ℕ × List ℕ × List ℕ

private def checkFields (n e k c u v d : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit n ++ (delimit e ++ encodeNat 2)) c &&
    decide (decodeNat [] < decodeNat k) &&
    all2 (column firstFrame) [] e u && all2 (column afterFrame) [] e v &&
    countCheck false (reframe u ++ reframe v) (List.replicate 4 false) &&
    countCheck false (reframe d) (List.replicate 2 false) &&
    allF hasExit (delimit e ++ d) d && budget n k d

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := DominatingSetInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

private theorem verify_iff {x w : Bits} {n k : ℕ} {es cs : Edges} {us vs ds : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hw : bitDecode w = some (cs, us, vs, ds)) :
    verify (x, w) = true ↔
      GraphColoring.Verification.ok n 2 es cs = true ∧ 0 < k ∧
      us = es.map Prod.fst ∧ vs = es.map Prod.snd ∧
      (∀ a, (us ++ vs).count a ≤ 3) ∧ ds.Nodup ∧ Crosses es ds ∧ k + ds.length = n := by
  obtain ⟨hn, hek⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hek
  obtain ⟨hc, huvd⟩ := decode_pair_fields hw
  obtain ⟨hu, hvd⟩ := decode_pair_fields huvd
  obtain ⟨hv, hd⟩ := decode_pair_fields hvd
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ encodeNat 2)) =
      some (n, es, 2) := by
    simp only [ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
      hn, he, show bitDecode (encodeNat 2) = some (2 : ℕ) from bitDecode_bitEncode (2 : ℕ),
      Option.map_some]
  have hcols : reframe (firstFrame (afterFrame w)) ++
      reframe (firstFrame (afterFrame (afterFrame w))) = bitEncode (us ++ vs) := by
    rw [reframe_eq hu, reframe_eq hv]
    change ((us.map bitEncode).map delimit).flatten ++ ((vs.map bitEncode).map delimit).flatten =
      (((us ++ vs).map bitEncode).map delimit).flatten
    simp
  have hleft := column_iff he hu firstFrame Prod.fst fun _ _ h =>
    Option.some.inj (decode_pair_fields h).1
  have hright := column_iff he hv afterFrame Prod.snd fun _ _ h =>
    Option.some.inj (decode_pair_fields h).2
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields,
    GraphColoring.Verification.gcCheck, hgc, hc, Bool.and_eq_true, decide_eq_true_eq,
    Option.some.inj hk, hleft, hright, hcols, reframe_eq hd, count_bound (us ++ vs) 3,
    count_bound ds 1, ← List.nodup_iff_count_le_one, exits_iff he hd, budget_iff _ _ hd,
    Option.some.inj hn, and_assoc]
  rfl

private theorem polyFields {n e k c u v d : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime e)
    (hk : IsPolyTime k) (hc : IsPolyTime c) (hu : IsPolyTime u) (hv : IsPolyTime v)
    (hd : IsPolyTime d) : IsPolyTime fun s => checkFields (n s) (e s) (k s) (c s) (u s) (v s)
      (d s) := by
  have hgc := (polyPair (polyPack hn (polyPack he (polyConst (encodeNat 2)))) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hleft := polyAll2 (P := column firstFrame)
    (polyNatEq ((a.comp f).comp f) (a.comp a)) (polyConst []) he hu
  have hright := polyAll2 (P := column afterFrame)
    (polyNatEq ((a.comp f).comp a) (a.comp a)) (polyConst []) he hv
  have hr : IsPolyTime reframe := polyBlocks _ _ _
  have deg := (polyPair (polyAppend (hu.comp hr) (hv.comp hr))
    (polyConst (List.replicate 4 false))).comp (isPolyTime_countCheck false)
  have nd := (polyPair (hd.comp hr) (polyConst (List.replicate 2 false))).comp
    (isPolyTime_countCheck false)
  have hit := polyNatEq f a
  have exits := combine Bool.or
    (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
      (polyNotB (polyAnyF (P := sameVertex) hit (a.comp a) (f.comp a))))
    (combine Bool.and (polyNatEq (f.comp f) (a.comp a))
      (polyNotB (polyAnyF (P := sameVertex) hit (a.comp f) (f.comp a))))
  have cross := polyAllF (P := hasExit)
    (polyAnyF (P := exitsAt) exits (polyPack a (f.comp a)) (f.comp f)) (polyPack he hd) hd
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have units (b : Bits) : IsPolyTime (marks b) := polyBlocks _ _ _
  have size := (polyPair (polyPack (hn.comp norm) (polyPack (hk.comp norm)
      (hd.comp (units (delimit (encodeNat 1))))))
    (polyAppend (polyConst [true]) (hd.comp (units [true])))).comp isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hgc (polyNatLt (polyConst []) hk))
      hleft) hright) deg) nd) cross) size

private theorem poly_verify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have a := polyAfterFrame
  have f := polyFirstFrame
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have l := polyDecodable_list polyDecodable_nat
  have validX := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have validW := polyDecodable_prod edges (polyDecodable_prod l (polyDecodable_prod l l))
  have fields := polyFields (x.comp f) ((x.comp a).comp f) ((x.comp a).comp a) (w.comp f)
    ((w.comp a).comp f) (((w.comp a).comp a).comp f) (((w.comp a).comp a).comp a)
  have raw := combine Bool.and (combine Bool.and (validX _ x) (validW _ w)) fields
  apply polyEncoded (raw.comp isPolyTime_singleton)
  rintro ⟨s, t⟩
  change [verify (unframeBits (firstFrame (delimit (bitEncode s) ++ bitEncode t)),
    unframeBits (afterFrame (delimit (bitEncode s) ++ bitEncode t)))] = [verify (s, t)]
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ## The quadratic certificate bound -/

private theorem certificate_length {x : Bits} {n k : ℕ} {es cs : Edges} {ds : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hw : DominatingSet.WellFormed (n, es, k))
    (hcs : cs.length = es.length) (hc : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length)
    (hd : ds.Nodup) (hcross : Crosses es ds) :
    (bitEncode (cs, es.map Prod.fst, es.map Prod.snd, ds)).length ≤ 64 * (x.length + 1) ^ 2 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega
  have hs : ds ⊆ endpoints es := by
    intro a ha
    obtain ⟨b, -, he⟩ := hcross _ ha
    rw [endpoints_eq]
    exact List.mem_map.mpr ⟨(a, b), he, rfl⟩
  have hb (a : ℕ) (ha : a ∈ endpoints es) : a.size ≤ x.length + 1 := by
    rw [endpoints_eq] at ha
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (arc_spec hw he).1.le).trans hn
  have hl := hd.length_le_of_subset hs
  simp only [endpoints, List.length_append, List.length_map] at hl
  have hd' := list_nat_encode_length_le ds (x.length + 1) fun a ha => hb a (hs ha)
  have hf := list_nat_encode_length_le (es.map Prod.fst) (x.length + 1)
    fun a ha => hb a (List.mem_append_left _ ha)
  have hg := list_nat_encode_length_le (es.map Prod.snd) (x.length + 1)
    fun a ha => hb a (List.mem_append_right _ ha)
  have hcol := GraphColoring.Verification.witness_length_le cs _ hc
  change (delimit (bitEncode cs) ++ (delimit (bitEncode (es.map Prod.fst)) ++
    (delimit (bitEncode (es.map Prod.snd)) ++ bitEncode ds))).length ≤ _
  simp only [List.length_map, List.length_append, length_delimit, hcs] at hf hg hcol ⊢
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hl,
    Nat.mul_le_mul_right (x.length + 1) hm, Nat.mul_le_mul hm hm]

/-- **DOMINATING SET on bipartite graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetBipartiteMaxDegreeThree_mem_NP :
    dominatingSetBipartiteMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, poly_verify, fun x => ?_⟩
  unfold dominatingSetBipartiteMaxDegreeThreeDec
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hpos, hle, hbip, hdeg⟩, hf⟩
      obtain ⟨cs, hc, hlen, hsmall⟩ := GraphColoring.Verification.complete
        (n := n) (es := es) (K := 2) hw hbip
      obtain ⟨ds, hd, hcross, hsize⟩ := complement_complete hle hf
      refine ⟨bitEncode (cs, es.map Prod.fst, es.map Prod.snd, ds), ?_, ?_⟩
      · simpa using certificate_length hx hw hlen hsmall hd hcross
      · exact (verify_iff hx (bitDecode_bitEncode _)).mpr
          ⟨hc, hpos, rfl, rfl, (degree_iff hw).mp hdeg, hd, hcross, hsize⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨cs, us, vs, ds⟩ := cert
        obtain ⟨hc, hp, rfl, rfl, hdeg, hd, hcross, hsize⟩ := (verify_iff hx hw).mp hv
        obtain ⟨hgood, hbip⟩ := GraphColoring.Verification.sound hc
        have hg : DominatingSet.WellFormed (n, es, k) := hgood
        exact ⟨⟨hg, hp, Nat.le.intro hsize, hbip, (degree_iff hg).mpr hdeg⟩,
          complement_sound hg hd hcross hsize⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
