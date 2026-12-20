/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# KEMENY SCORE with four voters belongs to NP

A certificate gives a ranking and, for each ballot, a list covering its inversions against
that ranking. Overcounting is harmless: the combined length of the lists must fit the budget.
For completeness we list exactly the inversions. The four ballots bound the number of candidates
by the input length, so the lists together take at most cubically many bits.

The verifier runs on the original frames, comparing decoded numbers even when their binary
encodings are noncanonical. A ranking lists all possible positions as well as all candidates;
this lets us search for positions using just loops over frames, never a loop up to an unchecked
binary number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Algorithms.Lean.Online.ListUpdate
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := List ℕ × List Pairs

/-! ### Rank and order checks -/

private def rankCheck (n r : Bits) : Bool :=
  frameCountEq n r && ((bitDecode (α := List ℕ) r).any fun v => decide v.Nodup) &&
    allF (fun m a => decide (decodeNat a < decodeNat m)) n r

private theorem rankCheck_iff {r : Bits} {v : List ℕ} (hr : bitDecode r = some v) (n : Bits) :
    rankCheck n r = true ↔ v.Perm (List.range (decodeNat n)) := by
  have he : allF (fun m a => decide (decodeNat a < decodeNat m)) n r =
      v.all fun a => decide (a < decodeNat n) := by
    apply allF_decode hr
    intro a i hi
    rw [Option.some.inj hi]
  simp only [rankCheck, frameCountEq_decode hr, hr, Option.any_some, he, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hl, hd⟩, hb⟩
    exact (List.subperm_of_subset hd fun x hx => List.mem_range.mpr (hb x hx)).perm_of_length_le
      (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, hp.nodup_iff.mpr List.nodup_range⟩,
      fun _ ha => List.mem_range.mp (hp.subset ha)⟩

-- The outer loop chooses `i` and the inner loop chooses `j`. The inner context is `(i,r,a,b)`.
private def positions (c j : Bits) : Bool :=
  let i := firstFrame c
  let r := firstFrame (afterFrame c)
  let ab := afterFrame (afterFrame c)
  decide (decodeNat i < decodeNat j) &&
    decide (decodeNat (frameAt i r) = decodeNat (firstFrame ab)) &&
    decide (decodeNat (frameAt j r) = decodeNat (afterFrame ab))

private def precedes (r a b : Bits) : Bool :=
  anyF (fun c i => anyF positions (delimit i ++ c) (firstFrame c))
    (delimit r ++ (delimit a ++ b)) r

private theorem precedes_iff {r : Bits} {v : List ℕ} {m : ℕ} (hr : bitDecode r = some v)
    (hp : v.Perm (List.range m)) {a b : Bits} (ha : decodeNat a ∈ v) (hb : decodeNat b ∈ v) :
    precedes r a b = true ↔ v.idxOf (decodeNat a) < v.idxOf (decodeNat b) := by
  obtain ⟨bs, hbs, he⟩ := Option.map_eq_some_iff.mp ((decode_list_nat r).symm.trans hr)
  have hpos (i : Bits) (hi : i ∈ bs) (z : ℕ) :
      decodeNat (frameAt i r) = z ↔ decodeNat i = v.idxOf z := by
    have hmem : decodeNat i ∈ v := he ▸ List.mem_map_of_mem hi
    have hlt : decodeNat i < v.length := by
      rw [hp.length_eq, List.length_range]
      exact List.mem_range.mp (hp.subset hmem)
    rw [Option.some.inj (frameAt_decode hr hlt)]
    constructor
    · rintro rfl
      exact ((hp.nodup_iff.mpr List.nodup_range).idxOf_getElem _ hlt).symm
    · intro h
      simpa only [h] using (List.getElem_idxOf (x := z) (xs := v) (h ▸ hlt))
  have hex (z : ℕ) (hz : z ∈ v) : ∃ i ∈ bs, decodeNat i = v.idxOf z := by
    apply List.mem_map.mp
    rw [he, hp.mem_iff, List.mem_range, ← List.length_range (n := m), ← hp.length_eq]
    exact List.idxOf_lt_length_of_mem hz
  simp only [precedes, anyF, firstFrame_delimit, hbs, List.any_eq_true, positions,
    afterFrame_delimit, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, ⟨hij, hi'⟩, hj'⟩
    rwa [← (hpos i hi _).mp hi', ← (hpos j hj _).mp hj']
  · intro h
    obtain ⟨i, hi, hi'⟩ := hex _ ha
    obtain ⟨j, hj, hj'⟩ := hex _ hb
    exact ⟨i, hi, j, hj, ⟨by rwa [hi', hj'], (hpos i hi _).mpr hi'⟩, (hpos j hj _).mpr hj'⟩

private def listed (l a b : Bits) : Bool :=
  anyF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) (delimit a ++ b) l

private theorem listed_iff {l : Bits} {L : Pairs} (hl : bitDecode l = some L) (a b : Bits) :
    listed l a b = true ↔ (decodeNat a, decodeNat b) ∈ L.toFinset := by
  unfold listed
  rw [anyF_decode (Q := fun p => decide ((decodeNat a, decodeNat b) = p)) hl]
  · simp
  · rintro q ⟨i, j⟩ hq
    obtain ⟨hi, hj⟩ := decode_pair_fields hq
    simp [Option.some.inj hi, Option.some.inj hj]

-- Check each ordered pair of candidates against the inversion list for this voter.
private def coveredPair (c b : Bits) : Bool :=
  let a := firstFrame c
  let v := firstFrame (afterFrame c)
  let p := firstFrame (afterFrame (afterFrame c))
  let l := afterFrame (afterFrame (afterFrame c))
  !(precedes v a b && precedes p b a) || listed l a b

private def covers (v p l : Bits) : Bool :=
  allF (fun c a => allF coveredPair (delimit a ++ c) (firstFrame c))
    (delimit v ++ (delimit p ++ l)) v

private theorem covers_iff {v p l : Bits} {V P : List ℕ} {L : Pairs} {m : ℕ}
    (hv : bitDecode v = some V) (hp : bitDecode p = some P) (hl : bitDecode l = some L)
    (hV : V.Perm (List.range m)) (hP : P.Perm (List.range m)) :
    covers v p l = true ↔ invSet V P ⊆ L.toFinset := by
  obtain ⟨bs, hbs, he⟩ := Option.map_eq_some_iff.mp ((decode_list_nat v).symm.trans hv)
  have hpair (a b : Bits) (ha : decodeNat a ∈ V) (hb : decodeNat b ∈ V) :
      coveredPair (delimit a ++ (delimit v ++ (delimit p ++ l))) b = true ↔
        ((decodeNat a, decodeNat b) ∈ invSet V P → (decodeNat a, decodeNat b) ∈ L.toFinset) := by
    have hsub := (hV.trans hP.symm).subset
    simp only [coveredPair, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, precedes_iff hv hV ha hb,
      precedes_iff hp hP (hsub hb) (hsub ha), listed_iff hl, invSet, Finset.mem_filter,
      Finset.mem_product, List.mem_toFinset, ha, hb, true_and, imp_iff_not_or]
  simp only [covers, allF, firstFrame_delimit, hbs, List.all_eq_true]
  constructor
  · intro hall
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, -⟩ := mem_of_mem_invSet hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (he.symm ▸ hx : x ∈ bs.map decodeNat)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (he.symm ▸ hy : y ∈ bs.map decodeNat)
    exact (hpair a b hx hy).mp (hall a ha b hb) hxy
  · intro h a ha b hb
    exact (hpair a b (he ▸ List.mem_map_of_mem ha) (he ▸ List.mem_map_of_mem hb)).mpr
      (fun hmem => h hmem)

/-! ### Checking the total budget -/

-- Concatenating two valid streams of frames appends their decoded lists.
private theorem decode_append {α : Type} [BitstringEncoding α] {x y : Bits} {a b : List α}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (x ++ y) = some (a ++ b) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some a at hx
  obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hp]
  have hf := List.mapM_eq_some_iff_forall₂.mp ha
  clear hp hx ha
  induction hf with
  | nil => exact hy
  | cons h _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, h,
      Option.bind_some, ih, Option.map_some, List.cons_append]

private theorem decode_flatten {x : Bits} {L : List Pairs} (hx : bitDecode x = some L) :
    bitDecode (unframeBits x) = some L.flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some L at hx
  obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hp]
  have hf := List.mapM_eq_some_iff_forall₂.mp ha
  clear hp hx ha
  induction hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, unframeBits, blocks_nil]
    rfl
  | cons h _ ih =>
    unfold unframeBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, List.flatMap_singleton',
      List.nil_append, List.append_nil, List.flatten_cons]
    exact decode_append h ih

private def ballot (c v l : Bits) : Bool :=
  rankCheck (firstFrame c) v && covers v (afterFrame c) l

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let vs := firstFrame (afterFrame x)
  let p := firstFrame w
  let ls := afterFrame w
  (bitDecode (α := KemenyScore.KemenyScoreInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    frameCountEq (bitEncode (4 : ℕ)) vs && rankCheck (firstFrame x) p &&
    all2 ballot (delimit (firstFrame x) ++ p) vs ls &&
    !frameLt (afterFrame (afterFrame x)) (unframeBits ls)

private def passes (m : ℕ) (P : List ℕ) (v : List ℕ) (l : Pairs) : Bool :=
  decide (v.Perm (List.range m) ∧ invSet v P ⊆ l.toFinset)

private theorem verify_iff {x w : Bits} {m k : ℕ} {V : List (List ℕ)} {P : List ℕ}
    {L : List Pairs} (hx : bitDecode x = some (m, V, k)) (hw : bitDecode w = some (P, L)) :
    verify (x, w) = true ↔ V.length = 4 ∧ P.Perm (List.range m) ∧ V.length = L.length ∧
      (V.zip L).all (fun q => passes m P q.1 q.2) = true ∧ L.flatten.length ≤ k := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hx
  obtain ⟨hv, hk⟩ := decode_pair_fields ht
  obtain ⟨hp, hl⟩ := decode_pair_fields hw
  have h4 : decodeNat (bitEncode (4 : ℕ)) = 4 := Option.some.inj (bitDecode_bitEncode (4 : ℕ))
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, frameCountEq_decode hv, h4,
    Bool.and_eq_true, decide_eq_true_eq, rankCheck_iff hp, Option.some.inj hm,
    frameLt_decode (decode_flatten hl), Option.some.inj hk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hP => ?_
  rw [all2_decode (Q := passes m P) hv hl, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro v l a b ha hb
  rw [Bool.eq_iff_iff, ballot, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    rankCheck_iff ha, Option.some.inj hm, passes, decide_eq_true_eq]
  exact and_congr_right fun h => covers_iff ha hp hb h hP

private theorem score_le {m : ℕ} {P : List ℕ} {V : List (List ℕ)} {L : List Pairs}
    (hlen : V.length = L.length) (h : (V.zip L).all (fun q => passes m P q.1 q.2) = true) :
    (∀ v ∈ V, v.Perm (List.range m)) ∧ (V.map fun v => inv v P).sum ≤ L.flatten.length := by
  induction V generalizing L with
  | nil => simp
  | cons v vs ih =>
    cases L with
    | nil => simp at hlen
    | cons l ls =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨hv, hsub⟩ := of_decide_eq_true h.1
      obtain ⟨hvs, hs⟩ := ih (Nat.succ.inj hlen) h.2
      rw [List.forall_mem_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      exact ⟨⟨hv, hvs⟩, Nat.add_le_add ((Finset.card_le_card hsub).trans l.toFinset_card_le) hs⟩

private noncomputable def tables (V : List (List ℕ)) (P : List ℕ) : List Pairs :=
  V.map fun v => (invSet v P).toList

private theorem tables_pass {m : ℕ} {V : List (List ℕ)} (P : List ℕ)
    (h : ∀ v ∈ V, v.Perm (List.range m)) :
    (V.zip (tables V P)).all (fun q => passes m P q.1 q.2) = true ∧
      (tables V P).flatten.length = (V.map fun v => inv v P).sum := by
  induction V with
  | nil => simp [tables]
  | cons v vs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨ha, hb⟩ := ih h.2
    change ((_ :: _).zip ((invSet v P).toList :: tables vs P)).all _ = true ∧
      ((invSet v P).toList :: tables vs P).flatten.length = _
    rw [List.zip_cons_cons, List.all_cons, ha]
    simp [hb, passes, h.1, inv]

/-! ### Polynomial running time -/

private theorem polyRankCheck {n r : Bits → Bits} (hn : IsPolyTime n) (hr : IsPolyTime r) :
    IsPolyTime fun s => rankCheck (n s) (r s) := by
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hn hr) (BanksWinner.polyNodupNat hr))
    (polyAllF (P := fun m a => decide (decodeNat a < decodeNat m))
      (polyNatLt polyAfterFrame polyFirstFrame) hn hr)

private theorem polyPrecedes {r a b : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => precedes (r s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have i := f.comp f
  have v := (f.comp g).comp f
  have ab := (f.comp g).comp g
  have h : IsPolyTime fun s => positions (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt i g)
      (polyNatEq (polyFrameAt i v) (ab.comp f))) (polyNatEq (polyFrameAt g v) (ab.comp g))
  exact polyAnyF (P := fun c j => anyF positions (delimit j ++ c) (firstFrame c))
    (polyAnyF h (polyPack g f) (f.comp f)) (polyPack hr (polyPack ha hb)) hr

private theorem polyListed {l a b : Bits → Bits} (hl : IsPolyTime l) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => listed (l s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold listed
  apply polyAnyF _ (polyPack ha hb) hl
  exact combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g))

private theorem polyCovers {v p l : Bits → Bits} (hv : IsPolyTime v) (hp : IsPolyTime p)
    (hl : IsPolyTime l) : IsPolyTime fun s => covers (v s) (p s) (l s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := f.comp f
  have v' := (f.comp g).comp f
  have pl := ((f.comp g).comp g).comp g
  have h : IsPolyTime fun s => coveredPair (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.and (polyPrecedes v' a g)
      (polyPrecedes (((f.comp g).comp g).comp f) g a))) (polyListed pl a g)
  exact polyAllF (P := fun c j => allF coveredPair (delimit j ++ c) (firstFrame c))
    (polyAllF h (polyPack g f) (f.comp f)) (polyPack hv (polyPack hp hl)) hv

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := g.comp hu
  have n := x.comp f
  have vs := (x.comp g).comp f
  have p := w.comp f
  have ls := w.comp g
  have hn := polyDecodable_nat
  have hr := polyDecodable_list hn
  have hi : PolyDecodable KemenyScore.KemenyScoreInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hr) hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hr
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn)))
  have hb : IsPolyTime fun s => ballot (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyRankCheck (f.comp f) (g.comp f))
      (polyCovers (g.comp f) (f.comp g) (g.comp g))
  have hdec := combine Bool.and (hi _ x) (hc _ w)
  have hfour := polyFrameCountEq (polyConst (bitEncode (4 : ℕ))) vs
  have hrows := polyAll2 hb (polyPack n p) vs ls
  have hcost := polyNotB (polyFrameLt ((x.comp g).comp g) (ls.comp hu))
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hdec hfour) (polyRankCheck n p)) hrows) hcost
  refine polyFromRaw h fun ⟨a, b⟩ => ?_
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate length and NP membership -/

private theorem certificate_bound {x : Bits} {m k : ℕ} {V : List (List ℕ)} {P : List ℕ}
    (hx : bitDecode x = some (m, V, k)) (hV : ∀ v ∈ V, v.Perm (List.range m))
    (h4 : V.length = 4) (hP : P.Perm (List.range m)) :
    (bitEncode (P, tables V P)).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hm : m ≤ x.length := by
    obtain ⟨p, r, h₁, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨s, t, h₂, hs, -⟩ := decoded_pair_parts hr
    have hsum := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hs
    obtain ⟨a, b, c, d, he⟩ := List.length_eq_four.mp h4
    have ha := (hV a (by simp [he])).length_eq
    rw [List.length_range] at ha
    simp only [he, List.map_cons, List.sum_cons] at hsum
    rw [h₁, h₂, List.length_append, List.length_append, length_delimit s]
    omega
  have hsize (a : ℕ) (ha : a < m) : a.size ≤ m :=
    Nat.size_le.mpr (ha.trans (Nat.lt_two_pow_self))
  have hπ := bounded_nat_list_encode_length_le P m (by simpa using hP.length_eq.le)
    fun _ ha => List.mem_range.mp (hP.subset ha)
  -- Sum the actual frame lengths, bounding each by a common maximum.
  have hframes {α : Type} [BitstringEncoding α] (as : List α) (B : ℕ)
      (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
      (bitEncode as).length ≤ as.length * (2 * B + 1) := by
    change ((as.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (2 * B + 1) ?_).trans (by simp)
    simp only [List.forall_mem_map, length_delimit]
    exact fun a ha => Nat.add_le_add_right (Nat.mul_le_mul_left _ (h a ha)) _
  have hrows := hframes (tables V P) (m * m * (2 * (2 * m + 1 + m) + 1)) (by
    intro row hrow
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrow
    have he : v.length = m := by simpa using (hV v hv).length_eq
    have hc : (invSet v P).toList.length ≤ m * m := by
      rw [Finset.length_toList, ← he]
      exact inv_le_sq v P
    refine (hframes _ (2 * m + 1 + m) ?_).trans (Nat.mul_le_mul_right _ hc)
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, -⟩ := mem_of_mem_invSet (Finset.mem_toList.mp hab)
    have ha' := hsize a (List.mem_range.mp ((hV v hv).subset ha))
    have hb' := hsize b (List.mem_range.mp ((hV v hv).subset hb))
    change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega)
  rw [show (tables V P).length = 4 by simp [tables, h4]] at hrows
  change (delimit (bitEncode P) ++ bitEncode (tables V P)).length ≤ _
  rw [List.length_append, length_delimit]
  refine le_trans ?_ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 3))
  ring_nf at hπ hrows ⊢
  omega

/-- **KEMENY SCORE with four voters belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kemenyScoreFourVoters_mem_NP :
    kemenyScoreFourVotersDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KemenyScore.KemenyScoreInstance) x with
  | none => simp [kemenyScoreFourVotersDec, hx, verify]
  | some i =>
    obtain ⟨m, V, k⟩ := i
    simp only [kemenyScoreFourVotersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hV, h4⟩, P, hP, hs⟩
      refine ⟨bitEncode (P, tables V P), ?_, ?_⟩
      · simpa using certificate_bound hx hV h4 hP
      · obtain ⟨ha, he⟩ := tables_pass P hV
        exact (verify_iff hx (bitDecode_bitEncode _)).mpr
          ⟨h4, hP, by simp [tables], ha, he.le.trans hs⟩
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at hw
      | some t =>
        obtain ⟨P, L⟩ := t
        obtain ⟨h4, hP, hlen, ha, hk⟩ := (verify_iff hx hd).mp hw
        obtain ⟨hV, hs⟩ := score_le hlen ha
        exact ⟨⟨hV, h4⟩, P, hP, hs.trans hk⟩

end MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters
