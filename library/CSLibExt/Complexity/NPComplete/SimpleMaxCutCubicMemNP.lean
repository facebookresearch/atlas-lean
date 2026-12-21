/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SIMPLE MAX CUT on cubic graphs belongs to NP

For a simple edge list, some cut meets the bound if and only if there are `K` distinct listed
edges that form a bipartite graph. The GRAPH COLORING verifier checks both the original list
(with `n` colors, to test just the edge-list conditions) and these `K` edges (with two colors).
The latter need not be in their original order: filtering the input restores that order without
losing edges.

To check cubicity, the certificate lists a record `(v, a, b, c)` for every vertex in increasing
order, with its three distinct neighbors. Every vertex of a cubic graph occurs among the edge
endpoints, so there are at most twice as many records as edges. The verifier loops over frames,
never up to an unchecked binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MaximumLeafSpanningTree (VRec ascending ascending_iff mem_of_pairwise length_encode_list_le
  length_encode_vrec_le pairEqRaw pairEqRaw_eq inListRaw keyLtRaw keyLtRaw_eq sentinel
  decode_sentinel decode_shift)
open GraphColoring.Verification (ok gcCheck sound complete witness_length_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Recognizing a vertex of degree three -/

private def listed (es : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  decide ((v, w) ∈ es) || decide ((w, v) ∈ es)

private def covered (r : VRec) (e : ℕ × ℕ) : Bool :=
  let among := fun w => decide (w = r.2.1) || decide (w = r.2.2.1) || decide (w = r.2.2.2)
  (!decide (e.1 = r.1) || among e.2) && (!decide (e.2 = r.1) || among e.1)

private def row (es : List (ℕ × ℕ)) (r : VRec) : Bool :=
  !decide (r.2.1 = r.2.2.1) && !decide (r.2.1 = r.2.2.2) && !decide (r.2.2.1 = r.2.2.2) &&
    listed es r.1 r.2.1 && listed es r.1 r.2.2.1 && listed es r.1 r.2.2.2 && es.all (covered r)

open Classical in
private theorem row_iff {n K : ℕ} {es : List (ℕ × ℕ)} (hw : MaxCut.WellFormed (n, es, K))
    (v : Fin n) (a b c : ℕ) :
    row es (v.val, a, b, c) = true ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((edgeGraph n es).neighborFinset v).image Fin.val = {a, b, c} := by
  have hm (w : ℕ) : w ∈ ((edgeGraph n es).neighborFinset v).image Fin.val ↔
      (v.val, w) ∈ es ∨ (w, v.val) ∈ es := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).2
    · rintro (h | h)
      · obtain ⟨-, hw', hn, -⟩ := hw.2 _ h
        exact ⟨⟨w, hw'⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨fun he => hn (congrArg Fin.val he), Or.inl h⟩, rfl⟩
      · obtain ⟨hw', -, hn, -⟩ := hw.2 _ h
        exact ⟨⟨w, hw'⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨fun he => hn (congrArg Fin.val he.symm), Or.inr h⟩, rfl⟩
  simp only [row, listed, covered, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Finset.ext_iff, hm, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, ha⟩, hb⟩, hc⟩, h⟩
    refine ⟨hab, hac, hbc, fun w => ⟨?_, ?_⟩⟩
    · rintro (he | he)
      · simpa [or_assoc] using (h (v.val, w) he).1
      · simpa [or_assoc] using (h (w, v.val) he).2
    · rintro (rfl | rfl | rfl) <;> assumption
  · rintro ⟨hab, hac, hbc, h⟩
    refine ⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, (h a).mpr (by simp)⟩, (h b).mpr (by simp)⟩,
      (h c).mpr (by simp)⟩, ?_⟩
    rintro ⟨x, y⟩ he
    constructor
    · by_cases hx : x = v.val
      · subst x
        exact Or.inr (or_assoc.mpr ((h y).mp (Or.inl he)))
      · exact Or.inl hx
    · by_cases hy : y = v.val
      · subst y
        exact Or.inr (or_assoc.mpr ((h x).mp (Or.inr he)))
      · exact Or.inl hy

open Classical in
private theorem rows_of_cubic {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hn : 0 < n) : ∃ R : List VRec, R.length = n ∧ ascending Prod.fst R (n, 0, 0, 0) = true ∧
      R.all (row es) = true ∧ (bitEncode R).length ≤ n * (2 * (7 * n + 3) + 1) := by
  have h (v : Fin n) : ∃ t : ℕ × ℕ × ℕ, row es (v.val, t) = true ∧
      t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
    let N := ((edgeGraph n es).neighborFinset v).image Fin.val
    have hN : N.card = 3 := by
      unfold N
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      exact hw.2.1 v
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp hN
    have hb (w : ℕ) (hm : w ∈ N) : w < n := by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hm
      exact u.isLt
    exact ⟨(a, b, c), (row_iff hw.1 v a b c).mpr ⟨hab, hac, hbc, he⟩,
      hb a (by simp [he]), hb b (by simp [he]), hb c (by simp [he])⟩
  choose t ht using h
  let R := (List.finRange n).map fun v => (v.val, t v)
  have hl : R.length = n := by simp [R]
  refine ⟨R, hl, ascending_iff.mpr ⟨List.ne_nil_of_length_pos (hl.symm ▸ hn), ?_, ?_⟩,
    List.all_eq_true.mpr ?_, ?_⟩
  · simpa only [R, List.map_map, Function.comp_def, List.map_coe_finRange_eq_range] using
      (List.pairwise_lt_range (n := n))
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact v.isLt
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact (ht v).1
  · rw [← hl] -- use the number of records as the list length
    refine length_encode_list_le R fun r hr => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    rw [hl]
    exact length_encode_vrec_le _ v.isLt (ht v).2.1 (ht v).2.2.1 (ht v).2.2.2

/-! ### Checking the cut and the records -/

private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List VRec

private def check (i : MaxCutInstance) (w : Cert) : Bool :=
  let (n, es, K) := i
  let (cut, colors, sides, R) := w
  ok n n es colors && ok n 2 cut sides && decide (0 < K) && decide (cut.length = K) &&
    cut.all (fun e => decide (e ∈ es)) && decide (R.length = n) &&
    ascending Prod.fst R (n, 0, 0, 0) && R.all (row es)

private theorem check_sound {i : MaxCutInstance} {w : Cert} (h : check i w = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cut, colors, sides, R⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨he, hc⟩, hK⟩, hl⟩, hsub⟩, hR⟩, ha⟩, hr⟩ := h
  have hw : MaxCut.WellFormed (n, es, K) := (sound he).1
  obtain ⟨hcw, ⟨col⟩⟩ := sound hc
  refine ⟨⟨hw, ?_, hK⟩, ?_⟩
  · intro v
    obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
    have hv := mem_of_pairwise hp (n := n) (by simpa only [List.forall_mem_map] using hb)
      (by rwa [List.length_map]) v.isLt
    obtain ⟨⟨u, a, b, c⟩, hu, huv⟩ := List.mem_map.mp hv
    change u = v.val at huv
    subst u
    have hcard := Finset.card_eq_three.mpr ⟨a, b, c, (row_iff hw v a b c).mp (hr _ hu)⟩
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
    exact hcard
  · let S := (Finset.univ.filter fun v : Fin n => col v = 0).image Fin.val
    have hs (v : Fin n) : v.val ∈ S ↔ col v = 0 := by
      simp [S, ← Fin.ext_iff]
    let C := es.filter fun e => decide (e ∈ cut)
    have hlen := hcw.1.subperm (l₂ := C) fun e he =>
      List.mem_filter.mpr ⟨hsub e he, decide_eq_true he⟩
    refine ⟨S, ?_, C, List.filter_sublist, hl ▸ hlen.length_le, ?_⟩
    · intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
      exact v.isLt
    · intro e he
      have hmem : e ∈ cut := of_decide_eq_true (List.mem_filter.mp he).2
      obtain ⟨hu, hv, hne, -⟩ := hcw.2 e hmem
      let x : Fin n := ⟨e.1, hu⟩
      let y : Fin n := ⟨e.2, hv⟩
      have hxy : col x ≠ col y := col.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl hmem⟩
      change (x.val ∈ S ∧ y.val ∉ S) ∨ (x.val ∉ S ∧ y.val ∈ S)
      simp only [hs x, hs y]
      omega

-- Every vertex must occur, even though the instance specifies the number of vertices in binary.
private theorem vertices_le {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K)) :
    n ≤ 2 * es.length := by
  classical
  have h : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro v hv
    let u : Fin n := ⟨v, List.mem_range.mp hv⟩
    have hd : 0 < (edgeGraph n es).degree u := by rw [hw.2.1 u]; decide
    obtain ⟨w, hw'⟩ := (SimpleGraph.degree_pos_iff_exists_adj _ _).mp hd
    rw [List.mem_append]
    rcases hw'.2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  simpa [two_mul] using (List.nodup_range.subperm h).length_le

private theorem check_complete {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : MaxCutInstance))
    (hw : WellFormed (n, es, K)) (hf : MaxCutFeasible (n, es, K)) :
    ∃ w : Cert, check (n, es, K) w = true ∧ (bitEncode w).length ≤ 150 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨S, -, L, hL, hK, hcross⟩ := hf
  dsimp only at hL hK
  let cut := L.take K
  have hs : cut.Sublist es := (List.take_sublist _ _).trans hL
  have hl : cut.length = K := by simp [cut, Nat.min_eq_left hK]
  have hp : 0 < K := hw.2.2
  have hn : 0 < n := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil L (List.ne_nil_of_length_pos (hp.trans_le hK))
    exact Nat.zero_lt_of_lt (hw.1.2 e (hL.subset he)).1
  have hcut : GraphColoring.WellFormed (n, cut, 2) := by
    refine ⟨hw.1.1.sublist hs, fun e he => ?_⟩
    obtain ⟨ha, hb, hne, hr⟩ := hw.1.2 e (hs.subset he)
    exact ⟨ha, hb, hne, fun h => hr (hs.subset h)⟩
  have hbip : GraphColoring.GraphColoringFeasible (n, cut, 2) := by
    let side : Fin n → Fin 2 := fun v => if v.val ∈ S then 0 else 1
    have sep (v w : Fin n) (h : (v.val, w.val) ∈ cut) : side v ≠ side w := by
      rcases hcross _ (List.mem_of_mem_take h) with ⟨hv, hw'⟩ | ⟨hv, hw'⟩ <;>
        simp [side, hv, hw']
    refine ⟨SimpleGraph.Coloring.mk side ?_⟩
    intro u v huv
    exact huv.2.elim (sep u v) fun h => (sep v u h).symm
  obtain ⟨sides, hside, hsl, hsb⟩ := complete hcut hbip
  have hall : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n es).colorable_of_fintype
  obtain ⟨colors, hcol, hcl, hcb⟩ := complete (n := n) (es := es) (K := n) hw.1 hall
  obtain ⟨R, hR, ha, hr, hsize⟩ := rows_of_cubic hw hn
  refine ⟨(cut, colors, sides, R), ?_, ?_⟩
  · simp only [check, hcol, hside, hp, hl, hR, ha, hr, decide_true, Bool.true_and,
      Bool.and_true, List.all_eq_true, decide_eq_true_eq]
    exact fun _ h => hs.subset h
  · have hm : es.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hk := hs.length_le.trans hm
    have hv := (vertices_le hw).trans (Nat.mul_le_mul_left 2 hm)
    have hc := witness_length_le colors (2 * es.length) hcb
    have hd := witness_length_le sides (2 * cut.length) hsb
    have he := witness_length_le cut n fun e h =>
      ⟨(hw.1.2 e (hs.subset h)).1, (hw.1.2 e (hs.subset h)).2.1⟩
    rw [hcl] at hc
    rw [hsl] at hd
    have h₁ : (bitEncode cut).length ≤ x.length * (6 * (2 * x.length) + 3) :=
      he.trans (by gcongr)
    have h₂ : (bitEncode colors).length ≤ x.length * (6 * (2 * x.length) + 3) :=
      hc.trans (by gcongr)
    have h₃ : (bitEncode sides).length ≤ x.length * (6 * (2 * x.length) + 3) :=
      hd.trans (by gcongr)
    have h₄ : (bitEncode R).length ≤ 2 * x.length * (2 * (7 * (2 * x.length) + 3) + 1) :=
      hsize.trans (by gcongr)
    change (delimit (bitEncode cut) ++ (delimit (bitEncode colors) ++
      (delimit (bitEncode sides) ++ bitEncode R))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith only [h₁, h₂, h₃, h₄]

/-! ### Reading the certificate on arbitrary bitstrings -/

private def listedRaw (E v w : List Bool) : Bool :=
  inListRaw E (delimit v ++ w) || inListRaw E (delimit w ++ v)

private def coveredRaw (r e : List Bool) : Bool :=
  covered (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (firstFrame (afterFrame (afterFrame r))),
    decodeNat (afterFrame (afterFrame (afterFrame r))))
    (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def rowRaw (E r : List Bool) : Bool :=
  let v := firstFrame r
  let a := firstFrame (afterFrame r)
  let b := firstFrame (afterFrame (afterFrame r))
  let c := afterFrame (afterFrame (afterFrame r))
  !decide (decodeNat a = decodeNat b) && !decide (decodeNat a = decodeNat c) &&
    !decide (decodeNat b = decodeNat c) && listedRaw E v a && listedRaw E v b &&
    listedRaw E v c && allF coveredRaw r E

private def fields (N E K C A B R : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) A &&
    gcCheck (delimit N ++ (delimit C ++ bitEncode (2 : ℕ))) B &&
    decide (0 < decodeNat K) && frameCountEq K C && allF inListRaw E C && frameCountEq N R &&
    all2 keyLtRaw [] R (afterFrame R ++ delimit (sentinel N)) && allF rowRaw E R

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := MaxCutInstance) x).isSome && (bitDecode (α := Cert) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

private theorem inListRaw_eq {E e : List Bool} {es : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hE : bitDecode E = some es) (he : bitDecode e = some p) :
    inListRaw E e = decide (p ∈ es) := by
  rw [inListRaw, anyF_decode hE (Q := fun q => decide (p = q)) fun _ _ h => pairEqRaw_eq he h]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rwa [of_decide_eq_true hpq]
  · exact fun hp => ⟨p, hp, decide_eq_true rfl⟩

private theorem listedRaw_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (v w : List Bool) : listedRaw E v w = listed es (decodeNat v) (decodeNat w) := by
  have hp (u z : List Bool) : bitDecode (delimit u ++ z) = some (decodeNat u, decodeNat z) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  rw [listedRaw, inListRaw_eq hE (hp v w), inListRaw_eq hE (hp w v), listed]

private theorem rowRaw_eq {E r : List Bool} {es : List (ℕ × ℕ)} {t : VRec}
    (hE : bitDecode E = some es) (ht : bitDecode r = some t) : rowRaw E r = row es t := by
  obtain ⟨v, a, b, c⟩ := t
  obtain ⟨hv, ht'⟩ := decode_pair_fields ht
  obtain ⟨ha, ht''⟩ := decode_pair_fields ht'
  obtain ⟨hb, hc⟩ := decode_pair_fields ht''
  have heq : allF coveredRaw r E = es.all (covered (v, a, b, c)) := by
    refine allF_decode hE fun e p he => ?_
    obtain ⟨hu, hw⟩ := decode_pair_fields he
    simp only [coveredRaw, Option.some.inj hv, Option.some.inj ha, Option.some.inj hb,
      Option.some.inj hc, Option.some.inj hu, Option.some.inj hw]
  simp only [rowRaw, listedRaw_eq hE, heq, Option.some.inj hv, Option.some.inj ha,
    Option.some.inj hb, Option.some.inj hc, row]

private theorem coloring_eq {N E K A : List Bool} {n k : ℕ} {es colors : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hk : bitDecode K = some k)
    (ha : bitDecode A = some colors) :
    gcCheck (delimit N ++ (delimit E ++ K)) A = ok n k es colors := by
  simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, hk, ha, Option.map_some]

private theorem verify_eq {x w : List Bool} {i : MaxCutInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cut, colors, sides, rs⟩ := c
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hc, hu⟩ := decode_pair_fields hw
  obtain ⟨ha, hv⟩ := decode_pair_fields hu
  obtain ⟨hb, hr⟩ := decode_pair_fields hv
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, coloring_eq hn he hn ha,
    coloring_eq hn hc (bitDecode_bitEncode (2 : ℕ)) hb, frameCountEq_decode hc,
    frameCountEq_decode hr, Option.some.inj hk, Option.some.inj hn, check]
  rw [allF_decode hc fun _ _ h => inListRaw_eq he h,
    all2_decode hr (decode_shift hr (decode_sentinel (firstFrame x))) fun _ _ _ _ h h' =>
      keyLtRaw_eq [] h h', allF_decode hr fun _ _ h => rowRaw_eq he h, Option.some.inj hn]
  rfl

/-! ### Polynomial time on the actual encoding -/

private theorem polyIn : IsPolyTime fun s => inListRaw (firstFrame s) (afterFrame s) := by
  have hp : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyAfterFrame))
  exact polyAnyF hp polyAfterFrame polyFirstFrame

private theorem polyListed {E v w : List Bool → List Bool} (he : IsPolyTime E)
    (hv : IsPolyTime v) (hw : IsPolyTime w) : IsPolyTime fun s => listedRaw (E s) (v s) (w s) := by
  have h {x y : List Bool → List Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => inListRaw (E s) (delimit (x s) ++ y s) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack he (polyPack hx hy)).comp polyIn
  exact combine Bool.or (h hv hw) (h hw hv)

private theorem polyCovered : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have v := f.comp f
  have a := (f.comp g).comp f
  have b := ((f.comp g).comp g).comp f
  have c := ((f.comp g).comp g).comp g
  have x := g.comp f
  have y := g.comp g
  have among {w : List Bool → List Bool} (hw : IsPolyTime w) :=
    combine Bool.or (combine Bool.or (polyNatEq hw a) (polyNatEq hw b)) (polyNatEq hw c)
  exact combine Bool.and (combine Bool.or (polyNotB (polyNatEq x v)) (among y))
    (combine Bool.or (polyNotB (polyNatEq y v)) (among x))

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have v := g.comp f
  have a := (g.comp g).comp f
  have b := ((g.comp g).comp g).comp f
  have c := ((g.comp g).comp g).comp g
  have hd := combine Bool.and (combine Bool.and (polyNotB (polyNatEq a b))
    (polyNotB (polyNatEq a c))) (polyNotB (polyNatEq b c))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hd
    (polyListed f v a)) (polyListed f v b)) (polyListed f v c)) (polyAllF polyCovered g f)

private theorem polyFields {N E K C A B R : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (ha : IsPolyTime A)
    (hb : IsPolyTime B) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (A s) (B s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hgc := GraphColoring.Verification.isPolyTime_gcCheck
  have h₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack hn (polyPack he hn)) ha).comp hgc
  have h₂ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack hn (polyPack hc (polyConst (bitEncode (2 : ℕ))))) hb).comp hgc
  have hlt : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  have hsent := (polyPack hn (polyConst [false, false])).comp
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hasc := polyAll2 hlt (polyConst []) hr
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hr.comp g) hsent)
  have hcut := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂)
    (polyNatLt (polyConst []) hk)) (polyFrameCountEq hk hc)) (polyAllF polyIn he hc)
  exact combine Bool.and (combine Bool.and (combine Bool.and hcut (polyFrameCountEq hn hr)) hasc)
    (polyAllF polyRow he hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp hu
  have w := g.comp hu
  have h := polyFields (x.comp f) ((x.comp g).comp f) ((x.comp g).comp g) (w.comp f)
    ((w.comp g).comp f) (((w.comp g).comp g).comp f) (((w.comp g).comp g).comp g)
  have d := polyDecodable_nat
  have p := polyDecodable_prod d d
  have l := polyDecodable_list p
  have di : PolyDecodable MaxCutInstance := polyDecodable_prod d (polyDecodable_prod l d)
  have dw : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d p)))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (di _ x) (dw _ w)) h) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **SIMPLE MAX CUT on cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleMaxCutCubic_mem_NP :
    simpleMaxCutCubicDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutCubicDec, verify, hx]
  | some i =>
    simp only [simpleMaxCutCubicDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, h, hl⟩ := check_complete hx hw hf
      exact ⟨bitEncode w, by simpa using hl, (verify_eq hx (bitDecode_bitEncode w)).trans h⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c => exact check_sound ((verify_eq hx hw).symm.trans h)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic
