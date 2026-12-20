/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShellabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.Preorder.Finite

/-!
# SHELLABILITY belongs to NP

For each fixed `d ≥ 2`, the certificate lists one row for each distinct facet, in shelling
order. The verifier compares rows as sets of vertices and checks each facet against all its
predecessors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (IsFacet topCard)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Face := Finset ℕ
private abbrev Bits := List Bool

/-! ### Facets and ridges -/

private theorem listed_card {d : ℕ} {i : ShellabilityInstance} (hi : WellFormed d i)
    {F : Face} (hF : F ∈ i.map List.toFinset) : F.card = d + 1 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hF
  obtain ⟨hn, hl⟩ := (wellFormed_iff d i).mp hi |>.2 s hs
  exact (List.toFinset_card_of_nodup hn).trans hl

private theorem facet_iff {d : ℕ} {i : ShellabilityInstance} (hi : WellFormed d i) (F : Face) :
    IsFacet (complex i) F ↔ F ∈ i.map List.toFinset := by
  have mem := mem_complex i
  have listed {G : Face} (h : G ∈ i.map List.toFinset) : G ∈ complex i :=
    (mem G).mpr ⟨G, h, Finset.Subset.refl _⟩
  constructor
  · intro h
    obtain ⟨G, hG, hFG⟩ := (mem F).mp h.1
    rwa [← h.2 G (listed hG) hFG]
  · intro hF
    refine ⟨listed hF, fun G hG hFG => ?_⟩
    obtain ⟨H, hH, hGH⟩ := (mem G).mp hG
    have he := Finset.eq_of_subset_of_card_le (hFG.trans hGH)
      (by rw [listed_card hi hH, listed_card hi hF])
    exact Finset.Subset.antisymm (he.symm ▸ hGH) hFG

-- For the predecessor G of F, H witnesses a ridge of F containing F ∩ G.
private def Ridge (F G H : Face) : Prop := ∃ v ∈ F, v ∉ G ∧ F.erase v ⊆ H

private theorem pure_iff {d : ℕ} (hd : 2 ≤ d) {F : Face} (hF : F.card = d + 1)
    (L : List Face) : IsPureOfCard (intersectionComplex F L) d ↔
      L ≠ [] ∧ ∀ G ∈ L, ∃ H ∈ L, Ridge F G H := by
  rw [isPureOfCard_iff]
  let C := intersectionComplex F L
  have mem := mem_intersectionComplex F L
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨?_, fun G hG => ?_⟩
    · rintro rfl
      have he : intersectionComplex F [] = ∅ := by ext; simp [mem_intersectionComplex]
      simp [topCard, he] at ht
      omega
    have hm := (mem (F ∩ G)).mpr ⟨Finset.inter_subset_left, G, hG, Finset.inter_subset_right⟩
    obtain ⟨T, hsub, hT, hmax⟩ := C.exists_le_maximal hm
    have hc := hp T hT ⟨hT, fun U hU hTU => le_antisymm (hmax hU hTU) hTU⟩
    obtain ⟨hTF, H, hH, hTH⟩ := (mem T).mp hT
    obtain ⟨v, hv, he⟩ := Finset.ssubset_iff_exists_subset_erase.mp
      (show T ⊂ F from ⟨hTF, fun h => by have := Finset.card_le_card h; omega⟩)
    refine ⟨H, hH, v, hv, fun hvG => ?_, ?_⟩
    · exact (Finset.mem_erase.mp (he (hsub (Finset.mem_inter.mpr ⟨hv, hvG⟩)))).1 rfl
    · rwa [← Finset.eq_of_subset_of_card_le he (by simp [Finset.card_erase_of_mem hv, hF, hc])]
  · rintro ⟨hne, h⟩
    have extend (T : Face) (hT : T ∈ C) : ∃ U ∈ C, T ⊆ U ∧ U.card = d := by
      obtain ⟨hTF, G, hG, hTG⟩ := (mem T).mp hT
      obtain ⟨H, hH, v, hv, hvG, hu⟩ := h G hG
      refine ⟨F.erase v, (mem _).mpr ⟨Finset.erase_subset _ _, H, hH, hu⟩, ?_, ?_⟩
      · exact fun x hx => Finset.mem_erase.mpr ⟨fun e => hvG (e ▸ hTG hx), hTF hx⟩
      · rw [Finset.card_erase_of_mem hv, hF, Nat.add_sub_cancel]
    constructor
    · apply le_antisymm
      · apply Finset.sup_le
        intro T hT
        obtain ⟨U, _, hTU, hc⟩ := extend T hT
        exact (Finset.card_le_card hTU).trans_eq hc
      · obtain ⟨G, hG⟩ := List.exists_mem_of_ne_nil L hne
        obtain ⟨U, hU, _, hc⟩ := extend ∅ ((mem _).mpr ⟨Finset.empty_subset _, G, hG,
          Finset.empty_subset _⟩)
        exact hc.ge.trans (Finset.le_sup (f := Finset.card) hU)
    · intro T hT hmax
      obtain ⟨U, hU, hTU, hc⟩ := extend T hT
      rwa [← hmax.2 U hU hTU]

private def Ordered (l : List Face) : Prop :=
  ∀ j k : Fin l.length, k.val < j.val → ∃ r : Fin l.length, r.val < j.val ∧ Ridge l[j] l[k] l[r]

private theorem ordered_iff {d : ℕ} (hd : 2 ≤ d) {l : List Face}
    (hc : ∀ F ∈ l, F.card = d + 1) : Ordered l ↔ l.Nodup ∧
      ∀ j : Fin l.length, 0 < j.val → IsPureOfCard (intersectionComplex l[j] (l.take j)) d := by
  have mem (j : Fin l.length) (G : Face) : G ∈ l.take j.val ↔
      ∃ k : Fin l.length, k.val < j.val ∧ l[k] = G := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [List.length_take] at hk
      exact ⟨⟨k, (lt_min_iff.mp hk).2⟩, (lt_min_iff.mp hk).1, (List.getElem_take ..).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.val, by simp [hk], List.getElem_take ..⟩
  constructor
  · intro h
    constructor
    · rw [List.Nodup, List.pairwise_iff_getElem]
      intro k j hk hj hkj e
      obtain ⟨r, _, v, hv, hn, _⟩ := h ⟨j, hj⟩ ⟨k, hk⟩ hkj
      exact hn (show v ∈ l[k] from e.symm ▸ (show v ∈ l[j] from hv))
    · intro j hj
      apply (pure_iff hd (hc _ (List.getElem_mem j.isLt)) _).mpr
      refine ⟨List.ne_nil_of_mem ((mem j _).mpr ⟨⟨0, by omega⟩, hj, rfl⟩), fun G hG => ?_⟩
      obtain ⟨k, hk, rfl⟩ := (mem j G).mp hG
      obtain ⟨r, hr, hR⟩ := h j k hk
      exact ⟨_, (mem j _).mpr ⟨r, hr, rfl⟩, hR⟩
  · rintro ⟨_, hp⟩ j k hk
    have h := (pure_iff hd (hc _ (List.getElem_mem j.isLt)) _).mp (hp j (by omega))
    obtain ⟨H, hH, hR⟩ := h.2 _ ((mem j _).mpr ⟨k, hk, rfl⟩)
    obtain ⟨r, hr, rfl⟩ := (mem j H).mp hH
    exact ⟨r, hr, hR⟩

/-! ### Comparing the input and the certificate -/

private def rowOK (d : ℕ) (_ a : Bits) : Bool :=
  ((bitDecode (α := List ℕ) a).any fun s => decide s.Nodup) && frameCountEq (bitEncode (d + 1)) a

private def well (d : ℕ) (x : Bits) : Bool := frameLt [] x && allF (rowOK d) [] x

private theorem well_spec {x : Bits} {i : ShellabilityInstance} (hx : bitDecode x = some i)
    (d : ℕ) : well d x = true ↔ WellFormed d i := by
  have he : decodeNat (bitEncode (d + 1)) = d + 1 :=
    Option.some.inj (bitDecode_bitEncode (d + 1))
  rw [well, frameLt_decode hx, allF_decode (P := rowOK d) (c := [])
    (Q := fun s => decide s.Nodup && decide (s.length = d + 1)) hx (fun a s ha => by
      rw [rowOK, ha, frameCountEq_decode ha, he]
      rfl)]
  simp [wellFormed_iff, show decodeNat [] = 0 from rfl, List.length_pos_iff]

private def hasVertex (a v : Bits) : Bool :=
  anyF (fun w u => decide (decodeNat u = decodeNat w)) v a

private theorem hasVertex_eq {a : Bits} {s : List ℕ} (ha : bitDecode a = some s) (v : Bits) :
    hasVertex a v = decide (decodeNat v ∈ s) := by
  rw [hasVertex, anyF_decode (Q := fun u => decide (u = decodeNat v)) ha
    (fun _ _ hu => by rw [Option.some.inj hu])]
  rw [Bool.eq_iff_iff]
  simp

private def same (a b : Bits) : Bool := allF hasVertex b a && allF hasVertex a b

private theorem same_eq {a b : Bits} {s t : List ℕ} (ha : bitDecode a = some s)
    (hb : bitDecode b = some t) : same a b = decide (s.toFinset = t.toFinset) := by
  have sub {p q : Bits} {u v : List ℕ} (hp : bitDecode p = some u) (hq : bitDecode q = some v) :
      allF hasVertex q p = true ↔ u.toFinset ⊆ v.toFinset := by
    rw [allF_decode (Q := fun x => decide (x ∈ v)) hp
      (fun _ _ hx => by rw [hasVertex_eq hq, Option.some.inj hx])]
    simp [Finset.subset_iff]
  rw [Bool.eq_iff_iff, same, Bool.and_eq_true, sub ha hb, sub hb ha, decide_eq_true_eq,
    Finset.Subset.antisymm_iff]

private def covered (x w : Bits) := allF (fun c a => anyF same a c) w x

private theorem covered_spec {x w : Bits} {i s : ShellabilityInstance} (hx : bitDecode x = some i)
    (hw : bitDecode w = some s) :
    covered x w = true ↔ i.map List.toFinset ⊆ s.map List.toFinset := by
  rw [covered, allF_decode (P := fun c a => anyF same a c) (c := w)
    (Q := fun a => s.any fun b => decide (a.toFinset = b.toFinset)) hx
    (fun _ _ ha => anyF_decode hw (fun _ _ hb => same_eq ha hb))]
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.subset_def, List.mem_map]
  grind

private def ridgeTest (a b c : Bits) : Bool :=
  anyF (fun p v => !hasVertex (firstFrame p) v &&
    allF (fun q u => decide (decodeNat u = decodeNat (firstFrame q)) || hasVertex (afterFrame q) u)
      (delimit v ++ afterFrame (afterFrame p)) (firstFrame (afterFrame p)))
    (delimit b ++ (delimit a ++ c)) a

private theorem ridgeTest_spec {a b c : Bits} {s t u : List ℕ} (ha : bitDecode a = some s)
    (hb : bitDecode b = some t) (hc : bitDecode c = some u) :
    ridgeTest a b c = true ↔ Ridge s.toFinset t.toFinset u.toFinset := by
  rw [ridgeTest, anyF_decode (Q := fun v => !decide (v ∈ t) &&
    s.all fun x => decide (x = v) || decide (x ∈ u)) ha (fun v n hv => by
      simp only [firstFrame_delimit, afterFrame_delimit, hasVertex_eq hb, Option.some.inj hv]
      congr 1
      apply allF_decode ha
      intro w m hw
      simp only [firstFrame_delimit, afterFrame_delimit, hasVertex_eq hc, Option.some.inj hw,
        Option.some.inj hv])]
  simp only [Ridge, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, Finset.subset_iff,
    Finset.mem_erase, List.mem_toFinset]
  grind

/-! ### Quantifying over positions in the shelling order -/

private def positions (w : Bits) : Bits := bitEncode (List.range (frameMarks w).length)

private theorem position_blocks {w : Bits} {s : ShellabilityInstance} (hw : bitDecode w = some s) :
    undelimitBlocks (positions w) = some ((List.range s.length).map bitEncode) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some s at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [positions, blocks_decode_sound hb, frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some bitDecode hm]
  exact undelimitBlocks_flatten_delimit _

private theorem at_position {w : Bits} {s : ShellabilityInstance} (hw : bitDecode w = some s)
    (j : Fin s.length) : bitDecode (frameAt (bitEncode j.val) w) = some s[j.val] := by
  have e : decodeNat (bitEncode j.val) = j.val := Option.some.inj (bitDecode_bitEncode j.val)
  simpa only [e] using frameAt_decode hw (j := bitEncode j.val) (e.symm ▸ j.isLt)

private def witnessAt (p r : Bits) : Bool :=
  let j := firstFrame p
  let k := firstFrame (afterFrame p)
  let w := afterFrame (afterFrame p)
  decide (decodeNat r < decodeNat j) && ridgeTest (frameAt j w) (frameAt k w) (frameAt r w)

private def earlierAt (p k : Bits) : Bool :=
  let j := firstFrame p
  let w := afterFrame p
  !decide (decodeNat k < decodeNat j) ||
    anyF witnessAt (delimit j ++ (delimit k ++ w)) (positions w)

private def orderedTest (w : Bits) : Bool :=
  allF (fun z j => allF earlierAt (delimit j ++ z) (positions z)) w (positions w)

private theorem orderedTest_spec {w : Bits} {s : ShellabilityInstance} (hw : bitDecode w = some s) :
    orderedTest w = true ↔ Ordered (s.map List.toFinset) := by
  have e (n : ℕ) : decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  simp only [orderedTest, allF, anyF, earlierAt, witnessAt, firstFrame_delimit, afterFrame_delimit,
    position_blocks hw, List.all_eq_true, List.any_eq_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, e, ← imp_iff_not_or]
  simp only [Ordered, Fin.forall_iff, Fin.exists_iff, List.length_map, Fin.getElem_fin,
    List.getElem_map]
  constructor
  · intro h j hj k hk hkj
    obtain ⟨r, hr, hrj, hR⟩ := h j hj k hk hkj
    exact ⟨r, hr, hrj, (ridgeTest_spec (at_position hw ⟨j, hj⟩) (at_position hw ⟨k, hk⟩)
      (at_position hw ⟨r, hr⟩)).mp hR⟩
  · intro h j hj k hk hkj
    obtain ⟨r, hr, hrj, hR⟩ := h j hj k hk hkj
    exact ⟨r, hr, hrj, (ridgeTest_spec (at_position hw ⟨j, hj⟩) (at_position hw ⟨k, hk⟩)
      (at_position hw ⟨r, hr⟩)).mpr hR⟩

/-! ### Polynomial running time on the raw bitstrings -/

private theorem polyHasVertex {a v : Bits → Bits} (ha : IsPolyTime a) (hv : IsPolyTime v) :
    IsPolyTime fun x => hasVertex (a x) (v x) := by
  refine polyAnyF ?_ hv ha
  exact polyNatEq polyAfterFrame polyFirstFrame

private theorem polyCovered {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => covered (x z) (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hv : IsPolyTime fun z => hasVertex (firstFrame z) (afterFrame z) := polyHasVertex f a
  have hs : IsPolyTime fun z => same (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyAllF hv a f) (polyAllF hv f a)
  refine polyAllF ?_ hw hx
  exact polyAnyF hs a f

private theorem polyRidgeTest {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun z => ridgeTest (a z) (b z) (c z) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have u := f.comp t
  refine polyAnyF ?_ (polyPack hb (polyPack ha hc)) ha
  refine combine Bool.and (polyNotB (polyHasVertex (f.comp f) t))
    (polyAllF ?_ (polyPack t (u.comp t)) (u.comp f))
  exact combine Bool.or (polyNatEq t (f.comp f)) (polyHasVertex u t)

private theorem polyPositions {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun z => positions (w z) := by
  have hm : IsPolyTime frameMarks := StreamScan.polyScan _ _ _
  have h := polyTabulate (hw.comp hm) (polyConst [])
    (f := fun i _ => delimit (encodeNat i.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  convert h using 2 with z
  change (((List.range (frameMarks (w z)).length).map bitEncode).map delimit).flatten = _
  simp only [Function.comp_apply, List.length_replicate, List.flatMap_def, List.map_map,
    Function.comp_def, BinaryNatEncoding.bitEncode_nat]

private theorem polyOrderedTest {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun z => orderedTest (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have j := f.comp f
  have u := f.comp a
  have v := u.comp a
  have hr : IsPolyTime fun z => witnessAt (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatLt a j) (polyRidgeTest (polyFrameAt j v)
      (polyFrameAt (u.comp f) v) (polyFrameAt a v))
  have hk : IsPolyTime fun z => earlierAt (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (polyNatLt a j))
      (polyAnyF hr (polyPack j (polyPack a u)) (polyPositions u))
  refine polyAllF ?_ hw (polyPositions hw)
  exact polyAllF hk (polyPack a f) (polyPositions f)

private def verify (d : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := ShellabilityInstance) q.1).isSome &&
    (bitDecode (α := ShellabilityInstance) q.2).isSome && well d q.1 &&
    covered q.1 q.2 && covered q.2 q.1 && orderedTest q.2

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hr : IsPolyTime fun z => rowOK d (firstFrame z) (afterFrame z) :=
    combine Bool.and (BanksWinner.polyNodupNat polyAfterFrame)
      (polyFrameCountEq (polyConst (bitEncode (d + 1))) polyAfterFrame)
  have hi := combine Bool.and (polyFrameLt (polyConst []) hx) (polyAllF hr (polyConst []) hx)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hd _ hx) (hd _ hw)) hi) (polyCovered hx hw)) (polyCovered hw hx))
    (polyOrderedTest hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, well]

private theorem verify_spec {x w : Bits} {i s : ShellabilityInstance} (hx : bitDecode x = some i)
    (hw : bitDecode w = some s) (d : ℕ) : verify d (x, w) = true ↔
    ((WellFormed d i ∧ i.map List.toFinset ⊆ s.map List.toFinset) ∧
      s.map List.toFinset ⊆ i.map List.toFinset) ∧ Ordered (s.map List.toFinset) := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true, well_spec hx,
    covered_spec hx hw, covered_spec hw hx, orderedTest_spec hw]

/-! ### Certificate size and correctness -/

private theorem representatives {i : ShellabilityInstance} {l : List Face}
    (h : l ⊆ i.map List.toFinset) :
    ∃ s : ShellabilityInstance, s ⊆ i ∧ s.map List.toFinset = l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons F l ih =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h List.mem_cons_self)
    obtain ⟨s, hs, rfl⟩ := ih (fun _ hg => h (List.mem_cons_of_mem _ hg))
    exact ⟨a :: s, List.cons_subset.mpr ⟨ha, hs⟩, rfl⟩

-- Charge each row at most its raw payload length, even for noncanonical binary input.
private theorem short {x : Bits} {i s : ShellabilityInstance} (hx : bitDecode x = some i)
    (hs : s.Subperm i) : (bitEncode s).length ≤ 11 * x.length := by
  let cost (a : List ℕ) := (bitEncode a).length / 3
  have hc := sum_le_of_decode cost (fun _ _ ha => by
    have := decoded_list_nat_encode_length_le ha
    unfold cost
    omega) hx
  have hsum : (s.map cost).sum ≤ (i.map cost).sum := by
    obtain ⟨t, hp, ht⟩ := List.subperm_iff.mp hs
    rw [← (hp.map cost).sum_eq]
    exact (ht.map cost).sum_le_sum (fun _ _ => Nat.zero_le _)
  have bound (t : ShellabilityInstance) :
      (bitEncode t).length ≤ 6 * (t.map cost).sum + 5 * t.length := by
    induction t with
    | nil => exact Nat.zero_le _
    | cons a t ih =>
      change (delimit (bitEncode a) ++ bitEncode t).length ≤ _
      simp only [List.length_append, length_delimit, List.map_cons, List.sum_cons,
        List.length_cons, cost] at ih ⊢
      omega
  have := hs.length_le.trans (decoded_list_length_le hx)
  have := bound s
  omega

/-- **SHELLABILITY belongs to NP for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem shellability_mem_NP (d : ℕ) (hd : 2 ≤ d) :
    shellabilityDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 11 * Polynomial.X, verify d, polyVerify d, fun x => ?_⟩
  rw [shellabilityDec_eq_true]
  cases hx : bitDecode (α := ShellabilityInstance) x with
  | none => simp [hx, verify]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', shellabilityFeasible_iff]
    constructor
    · rintro ⟨hi, l, hn, hf, hall, hp⟩
      have hli : l ⊆ i.map List.toFinset := fun F hF => (facet_iff hi F).mp (hf F hF)
      obtain ⟨s, hs, rfl⟩ := representatives hli
      refine ⟨bitEncode s, ?_, (verify_spec hx (bitDecode_bitEncode s) d).mpr
        ⟨⟨⟨hi, ?_⟩, hli⟩, (ordered_iff hd (fun _ h => listed_card hi (hli h))).mpr ⟨hn, hp⟩⟩⟩
      · simpa using short hx ((hn.of_map _).subperm hs)
      · intro F hF
        have h := (facet_iff hi F).mpr hF
        exact hall F h.1 h
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := ShellabilityInstance) w with
      | none => simp [verify, hw] at hv
      | some s =>
        obtain ⟨⟨⟨hi, his⟩, hsi⟩, ho⟩ := (verify_spec hx hw d).mp hv
        obtain ⟨hn, hp⟩ := (ordered_iff hd (fun _ h => listed_card hi (hsi h))).mp ho
        exact ⟨hi, s.map List.toFinset, hn, fun F hF => (facet_iff hi F).mpr (hsi hF),
          fun F _ h => his ((facet_iff hi F).mp h), hp⟩

end MetaMathlibExt.Complexity.NPComplete.Shellability
