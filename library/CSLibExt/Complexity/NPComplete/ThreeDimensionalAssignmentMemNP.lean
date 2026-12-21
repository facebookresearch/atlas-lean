/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# 3-DIMENSIONAL ASSIGNMENT belongs to NP

The certificate lists the triples and, separately, their three projections and their costs.
A simultaneous scan checks each list against the triples. A projection covers its axis exactly
once if it has the right length, is in range and has no duplicates. The verifier checks the
sum by including the unused budget as one more cost and selecting every entry in SUBSET SUM.

The verifier works on frames of the original input, not on a promise of canonical encoding.
It normalizes binary numbers before counting equal frames or invoking SUBSET SUM. No loop runs
up to a binary dimension: on yes-instances all three dimensions equal the number of outer rows,
even when the table is empty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Certificates on decoded instances -/

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := List Entry × List ℕ × List ℕ × List ℕ × ℕ × List ℕ

private def values {i : ThreeDimensionalAssignmentInstance} (t : Triple i) : Entry :=
  (t.1, t.2.1, t.2.2)

private def price (rows : List (List (List ℕ))) (e : Entry) : ℕ :=
  ((rows.getD e.1 []).getD e.2.1 []).getD e.2.2 0

private def Axis (n : ℕ) (f : Entry → ℕ) (T : List Entry) (X : List ℕ) : Prop :=
  T.length = n ∧ T.map f = X ∧ X.Nodup ∧ ∀ a ∈ X, a < n

private def Checked (i : ThreeDimensionalAssignmentInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ Axis i.1 Prod.fst c.1 c.2.1 ∧
    Axis i.2.1 (fun e => e.2.1) c.1 c.2.2.1 ∧ Axis i.2.2.1 (fun e => e.2.2) c.1 c.2.2.2.1 ∧
    c.1.map (price i.2.2.2.1) = c.2.2.2.2.2 ∧ c.2.2.2.2.1 + c.2.2.2.2.2.sum = i.2.2.2.2

/-- For a list without repetitions, singleton fibres are equivalent to the length and
non-repetition tests on a coordinate. -/
private theorem fibres_iff {α : Type} [DecidableEq α] {n : ℕ} (f : α → Fin n)
    {L : List α} (hL : L.Nodup) :
    (∀ a, (L.toFinset.filter fun t => f t = a).card = 1) ↔
      L.length = n ∧ (L.map fun t => (f t).val).Nodup := by
  have hl := List.toFinset_card_of_nodup hL
  constructor
  · intro h
    have hc := Finset.card_eq_sum_card_fiberwise (s := L.toFinset) (t := Finset.univ)
      (f := f) fun _ _ => Finset.mem_univ _
    refine ⟨by simpa [h, hl] using hc, hL.map_on ?_⟩
    intro x hx y hy he
    have hu := Finset.card_le_one.mp (h (f y)).le
    exact hu x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, Fin.ext he⟩)
      y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, rfl⟩)
  · rintro ⟨hlen, hnd⟩ a
    have hinj : Set.InjOn f L.toFinset := fun _ hx _ hy he =>
      List.inj_on_of_nodup_map hnd (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
        (congrArg Fin.val he)
    have hall : L.toFinset.image f = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_iff.mpr hinj, hl, hlen, Fintype.card_fin])
    have ha : a ∈ L.toFinset.image f := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
    refine le_antisymm (Finset.card_le_one.mpr ?_) (Finset.card_pos.mpr ⟨x, by simp [hx, he]⟩)
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    exact hinj hy.1 hz.1 (hy.2.trans hz.2.symm)

private theorem sound {i : ThreeDimensionalAssignmentInstance} {c : Certificate}
    (h : Checked i c) : WellFormed i ∧ ThreeDimensionalAssignmentFeasible i := by
  obtain ⟨T, X, Y, W, s, B⟩ := c
  simp only [Checked, Axis] at h
  obtain ⟨hw, ⟨lx, rfl, nx, bx⟩, ⟨ly, rfl, ny, by'⟩, ⟨lz, rfl, nz, bz⟩, rfl, hs⟩ := h
  let lift : {e // e ∈ T} → Triple i := fun e =>
    (⟨e.val.1, bx _ (List.mem_map_of_mem e.property)⟩,
     ⟨e.val.2.1, by' _ (List.mem_map_of_mem e.property)⟩,
     ⟨e.val.2.2, bz _ (List.mem_map_of_mem e.property)⟩)
  let L := T.attach.map lift
  have hT : L.map values = T := by
    rw [show L = T.attach.map lift from rfl, List.map_map]
    exact List.attach_map_val (f := id) |>.trans (List.map_id _)
  change (T.map Prod.fst).Nodup at nx
  change (T.map (fun e => e.2.1)).Nodup at ny
  change (T.map (fun e => e.2.2)).Nodup at nz
  rw [← hT, List.map_map] at nx ny nz
  have hL := List.Nodup.of_map _ nx
  have len : L.length = T.length := by simp [L]
  refine ⟨hw, L.toFinset, (fibres_iff Prod.fst hL).mpr ⟨len.trans lx, nx⟩,
    (fibres_iff (fun t => t.2.1) hL).mpr ⟨len.trans ly, ny⟩,
    (fibres_iff (fun t => t.2.2) hL).mpr ⟨len.trans lz, nz⟩, ?_⟩
  rw [List.sum_toFinset _ hL]
  have he : L.map (cost i) = T.map (price i.2.2.2.1) := by
    conv => rhs; rw [← hT, List.map_map]
    rfl
  rw [he]
  exact (Nat.le_add_left _ s).trans_eq hs

private theorem complete {i : ThreeDimensionalAssignmentInstance} (hw : WellFormed i)
    (hf : ThreeDimensionalAssignmentFeasible i) : ∃ c, Checked i c := by
  obtain ⟨A, hx, hy, hz, hs⟩ := hf
  rw [← A.toList_toFinset] at hx hy hz hs
  have hL := A.nodup_toList
  obtain ⟨lx, nx⟩ := (fibres_iff Prod.fst hL).mp hx
  obtain ⟨ly, ny⟩ := (fibres_iff (fun t => t.2.1) hL).mp hy
  obtain ⟨lz, nz⟩ := (fibres_iff (fun t => t.2.2) hL).mp hz
  rw [List.sum_toFinset _ hL] at hs
  let B := A.toList.map (cost i)
  let T := A.toList.map values
  refine ⟨(T, T.map Prod.fst, T.map (fun e => e.2.1), T.map (fun e => e.2.2),
    i.2.2.2.2 - B.sum, B), hw, ?_, ?_, ?_, ?_, Nat.sub_add_cancel hs⟩
  all_goals simp only [Axis, T, List.length_map, List.map_map, List.forall_mem_map, true_and]
  · exact ⟨lx, nx, fun t _ => t.1.isLt⟩
  · exact ⟨ly, ny, fun t _ => t.2.1.isLt⟩
  · exact ⟨lz, nz, fun t _ => t.2.2.isLt⟩
  · rfl

/-! ### A bound in terms of the input bit length -/

private theorem short {x : List Bool} {i : ThreeDimensionalAssignmentInstance}
    (hx : bitDecode x = some i) {c : Certificate} (h : Checked i c) :
    (bitEncode c).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨T, X, Y, W, s, B⟩ := c
  simp only [Checked, Axis] at h
  obtain ⟨hw, ⟨lx, ex, -, bx⟩, ⟨ly, ey, -, by'⟩, ⟨lz, ez, -, bz⟩, eb, hs⟩ := h
  obtain ⟨-, h₁⟩ := decode_pair_fields hx
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨-, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hr, hk⟩ := decode_pair_fields h₃
  have lt : T.length ≤ x.length := by
    have h₄ := decoded_list_length_le hr
    have h₅ := length_frames (afterFrame (afterFrame (afterFrame x)))
    have h₆ := length_afterFrame_le (afterFrame (afterFrame x))
    have h₇ := length_afterFrame_le (afterFrame x)
    have h₈ := length_afterFrame_le x
    exact lx.le.trans (hw.1.ge.trans (h₄.trans (by omega)))
  have lk : i.2.2.2.2.size ≤ x.length + 1 := by
    rw [← (Option.some.inj hk : decodeNat _ = i.2.2.2.2)]
    refine (KFacilityLocation.size_decodeNat_le _).trans (Nat.add_le_add_right ?_ _)
    exact (length_afterFrame_le _).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _)))
  have axisBound {n : ℕ} {f : Entry → ℕ} {U : List ℕ} (l : T.length = n) (e : T.map f = U)
      (b : ∀ a ∈ U, a < n) : (bitEncode U).length ≤ x.length * (2 * x.length + 1) ∧
        ∀ t ∈ T, (f t).size ≤ x.length := by
    subst U
    have hb := fun a ha => (b a ha).trans_le (l ▸ lt : n ≤ x.length)
    exact ⟨bounded_nat_list_encode_length_le _ _ (by simpa using lt) hb,
      fun t ht => Nat.size_le.mpr ((hb _ (List.mem_map_of_mem ht)).trans Nat.lt_two_pow_self)⟩
  obtain ⟨hX, htx⟩ := axisBound lx ex bx
  obtain ⟨hY, hty⟩ := axisBound ly ey by'
  obtain ⟨hW, htw⟩ := axisBound lz ez bz
  have hT : (bitEncode T).length ≤ x.length * (2 * (5 * x.length + 2) + 1) := by
    refine (MaximumLeafSpanningTree.length_encode_list_le T (B := 5 * x.length + 2) ?_).trans
      (Nat.mul_le_mul_right _ lt)
    intro t ht
    change (delimit (bitEncode t.1) ++ bitEncode t.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have := htx t ht
    have := hty t ht
    have := htw t ht
    omega
  have hB : (bitEncode B).length ≤ x.length * (2 * (x.length + 1) + 1) := by
    refine (list_nat_encode_length_le B (x.length + 1) fun b hb => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [← eb, List.length_map]; exact lt))
    exact (Nat.size_le_size ((List.le_sum_of_mem hb).trans
      ((Nat.le_add_left _ s).trans_eq hs))).trans lk
  have hS := (Nat.size_le_size ((Nat.le_add_right s _).trans_eq hs)).trans lk
  change (delimit (bitEncode T) ++ (delimit (bitEncode X) ++ (delimit (bitEncode Y) ++
    (delimit (bitEncode W) ++ (delimit (bitEncode s) ++ bitEncode B))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### Multiplicity and sum checks on binary lists -/

private abbrev Bits := List Bool

/-- Copy each payload, appending the implicit high bit before closing its frame. -/
private def canonical : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun l => delimit (if l = some false then [true] else []))

private theorem canonical_decode {u : Bits} {U : List ℕ} (h : bitDecode u = some U) :
    canonical u = ((U.map encodeNat).map delimit).flatten := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp]
  clear h hp
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    have he : normalizeNat p = p ++ (if p.getLast? = some false then [true] else []) := by
      unfold normalizeNat; split <;> simp
    simp only [List.map_cons, List.flatten_cons, ← normalizeNat_eq_encode_decode, he,
      FrameMap.delimit_append]
    rw [canonical, blocks_frame, List.nil_append, ← canonical, ih]

private def distinctRaw (u : Bits) : Bool :=
  FrameCount.countCheck false (canonical u) [true, true]

private theorem distinct_iff {u : Bits} {U : List ℕ} (h : bitDecode u = some U) :
    distinctRaw u = true ↔ U.Nodup := by
  have inj : Function.Injective encodeNat := fun a b hab => by
    simpa only [decode_encodeNat] using congrArg decodeNat hab
  rw [distinctRaw, canonical_decode h, ← List.nodup_map_iff inj]
  generalize U.map encodeNat = l
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le,
    List.nodup_iff_count_le_one]
  exact ⟨fun hall a => by
    by_cases ha : a ∈ l
    · exact Nat.le_of_lt_succ (hall a ha)
    · rw [List.count_eq_zero_of_not_mem ha]; decide,
    fun hall a _ => Nat.lt_succ_of_le (hall a)⟩

/-- The final pair of certificate fields is also a list: slack followed by costs. -/
private def budgetRaw (k u : Bits) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat k) ++ canonical u) (marks [true] (canonical u))

private theorem budget_iff {k u : Bits} {s : ℕ} {B : List ℕ} (h : bitDecode u = some (s, B)) :
    budgetRaw k u = true ↔ s + B.sum = decodeNat k := by
  have hd : bitDecode u = some (s :: B) := by
    obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts h
    rw [decode_list_delimit, ha, Option.bind_some, hr, Option.map_some]
  have he (l : List ℕ) : delimit (normalizeNat k) ++ ((l.map encodeNat).map delimit).flatten =
      encodeSS l (decodeNat k) := by
    simp only [encodeSS, normalizeNat_eq_encode_decode, List.flatMap_def, List.map_map,
      Function.comp_def]
  rw [budgetRaw, canonical_decode hd, he, marks_frames, List.length_map,
    List.flatten_replicate_singleton, SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, List.sum_cons]

/-! ### Simultaneous scans and table lookup -/

/-- Check that the numbers in `u` are the results of applying `g` with context `c` to
successive entries of `t`. -/
private def matchesRaw (g : Bits → Bits → Bits) (c t u : Bits) : Bool :=
  all2 (fun d e a => decide (decodeNat (g d e) = decodeNat a)) c t u

private theorem matches_iff {g : Bits → Bits → Bits} {c t u : Bits} {f : Entry → ℕ}
    {T : List Entry} {U : List ℕ} (ht : bitDecode t = some T) (hu : bitDecode u = some U)
    (hg : ∀ e a, bitDecode e = some a → decodeNat (g c e) = f a) :
    matchesRaw g c t u = true ↔ T.map f = U := by
  rw [matchesRaw, all2_decode ht hu (Q := fun e a => decide (f e = a)) (by
    intro e a v b he ha
    rw [hg e v he, (Option.some.inj ha : decodeNat a = b)])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  exact and_congr_right fun _ => ⟨fun h _ _ hp => h _ hp, fun h p hp => h hp⟩

private def axisRaw (g : Bits → Bits) (n t u : Bits) : Bool :=
  frameCountEq n t && (matchesRaw (fun _ => g) [] t u && (distinctRaw u &&
    allF (fun d a => decide (decodeNat a < decodeNat d)) n u))

private theorem axis_iff {g : Bits → Bits} {n t u : Bits} {f : Entry → ℕ}
    {T : List Entry} {U : List ℕ} (ht : bitDecode t = some T) (hu : bitDecode u = some U)
    (hg : ∀ e a, bitDecode e = some a → decodeNat (g e) = f a) :
    axisRaw g n t u = true ↔ Axis (decodeNat n) f T U := by
  simp only [axisRaw, Bool.and_eq_true, frameCountEq_decode ht, decide_eq_true_eq,
    matches_iff ht hu (g := fun _ => g) (f := f) hg, distinct_iff hu, Axis]
  rw [allF_decode hu (Q := fun a => decide (a < decodeNat n)) (by
    intro a b ha; rw [(Option.some.inj ha : decodeNat a = b)])]
  simp only [List.all_eq_true, decide_eq_true_eq]

-- An out-of-range lookup gives the empty payload, which decodes to the appropriate default
-- at each level of the cost table: an empty list or zero.
private theorem lookup_decode {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode [] = some d) {r : Bits} {R : List α} (hr : bitDecode r = some R) (j : Bits) :
    bitDecode (frameAt j r) = some (R.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < R.length
  · rw [List.getD_eq_getElem _ _ hj]; exact frameAt_decode hr hj
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some R at hr
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hr
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hp, List.getD_eq_default _ _ (show ps.length ≤ decodeNat j by omega),
    List.getD_eq_default _ _ (le_of_not_gt hj), hd]

private def priceRaw (r e : Bits) : Bits :=
  frameAt (afterFrame (afterFrame e))
    (frameAt (firstFrame (afterFrame e)) (frameAt (firstFrame e) r))

private theorem price_eq {r e : Bits} {R : List (List (List ℕ))} {v : Entry}
    (hr : bitDecode r = some R) (he : bitDecode e = some v) :
    decodeNat (priceRaw r e) = price R v := by
  obtain ⟨hx, h⟩ := decode_pair_fields he
  obtain ⟨hy, hz⟩ := decode_pair_fields h
  have h₁ := lookup_decode (d := []) rfl hr (firstFrame e)
  have h₂ := lookup_decode (d := []) rfl h₁ (firstFrame (afterFrame e))
  have h₃ := lookup_decode (d := 0) rfl h₂ (afterFrame (afterFrame e))
  rw [priceRaw, (Option.some.inj h₃ : decodeNat _ = _), (Option.some.inj hx : decodeNat _ = _),
    (Option.some.inj hy : decodeNat _ = _), (Option.some.inj hz : decodeNat _ = _)]
  rfl

private def shapeRaw (p q r rows k : Bits) : Bool :=
  frameCountEq p rows && (allF frameCountEq q rows &&
    (allF (fun d row => allF frameCountEq d row) r rows && decide (decodeNat [] < decodeNat k)))

private theorem shape_iff {p q r rows k : Bits} {R : List (List (List ℕ))}
    (hr : bitDecode rows = some R) : shapeRaw p q r rows k = true ↔
      WellFormed (decodeNat p, decodeNat q, decodeNat r, R, decodeNat k) := by
  have cols (row : Bits) (a : List (List ℕ)) (ha : bitDecode row = some a) :
      allF frameCountEq r row = a.all (fun col => decide (col.length = decodeNat r)) :=
    allF_decode ha fun _ _ hc => frameCountEq_decode hc r
  rw [shapeRaw, frameCountEq_decode hr,
    allF_decode hr (fun _ _ ha => frameCountEq_decode ha q), allF_decode hr cols]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, WellFormed]
  rfl

private def checkRaw (x w : Bits) : Bool :=
  let p := firstFrame x
  let q := firstFrame (afterFrame x)
  let r := firstFrame (afterFrame (afterFrame x))
  let rows := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let k := afterFrame (afterFrame (afterFrame (afterFrame x)))
  let t := firstFrame w
  let a := firstFrame (afterFrame w)
  let b := firstFrame (afterFrame (afterFrame w))
  let d := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let u := afterFrame (afterFrame (afterFrame (afterFrame w)))
  shapeRaw p q r rows k && (axisRaw firstFrame p t a &&
    (axisRaw (firstFrame ∘ afterFrame) q t b && (axisRaw (afterFrame ∘ afterFrame) r t d &&
      (matchesRaw priceRaw rows t (afterFrame u) && budgetRaw k u))))

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := ThreeDimensionalAssignmentInstance) z.1).isSome &&
    ((bitDecode (α := Certificate) z.2).isSome && checkRaw z.1 z.2)

private theorem verify_iff {x w : Bits} {i : ThreeDimensionalAssignmentInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Checked i c := by
  obtain ⟨hp, h₁⟩ := decode_pair_fields hx
  obtain ⟨hq, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hr, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hR, hk⟩ := decode_pair_fields h₃
  obtain ⟨ht, ha⟩ := decode_pair_fields hw
  obtain ⟨hX, hb⟩ := decode_pair_fields ha
  obtain ⟨hY, hd⟩ := decode_pair_fields hb
  obtain ⟨hW, hu⟩ := decode_pair_fields hd
  have hB := (decode_pair_fields hu).2
  have fst (e : Bits) (v : Entry) (he : bitDecode e = some v) :
      decodeNat (firstFrame e) = v.1 := Option.some.inj (decode_pair_fields he).1
  have snd (e : Bits) (v : Entry) (he : bitDecode e = some v) :
      decodeNat ((firstFrame ∘ afterFrame) e) = v.2.1 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields he).2).1
  have trd (e : Bits) (v : Entry) (he : bitDecode e = some v) :
      decodeNat ((afterFrame ∘ afterFrame) e) = v.2.2 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields he).2).2
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true]
  rw [shape_iff hR, axis_iff ht hX (f := Prod.fst) fst,
    axis_iff ht hY (f := fun v => v.2.1) snd, axis_iff ht hW (f := fun v => v.2.2) trd,
    matches_iff ht hB (f := price i.2.2.2.1) (fun _ _ he => price_eq hR he), budget_iff hu,
    (Option.some.inj hp : decodeNat _ = i.1), (Option.some.inj hq : decodeNat _ = i.2.1),
    (Option.some.inj hr : decodeNat _ = i.2.2.1), (Option.some.inj hk : decodeNat _ = i.2.2.2.2)]
  rfl

/-! ### Polynomial running time -/

private theorem polyCanonical : IsPolyTime canonical := polyBlocks _ _ _

private theorem polyAxis {g n t u : Bits → Bits} (hg : IsPolyTime g)
    (hn : IsPolyTime n) (ht : IsPolyTime t) (hu : IsPolyTime u) :
    IsPolyTime fun s => axisRaw g (n s) (t s) (u s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm : IsPolyTime fun s => matchesRaw (fun _ => g) [] (t s) (u s) :=
    polyAll2 (P := fun _ e a => decide (decodeNat (g e) = decodeNat a))
      (polyNatEq ((hA.comp hF).comp hg) (hA.comp hA)) (polyConst []) ht hu
  have hd : IsPolyTime fun s => distinctRaw (u s) :=
    (polyPair (hu.comp polyCanonical) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (polyFrameCountEq hn ht) (combine Bool.and hm
    (combine Bool.and hd (polyAllF (P := fun d a => decide (decodeNat a < decodeNat d))
      (polyNatLt hA hF) hn hu)))

private theorem polyBudget {k u : Bits → Bits} (hk : IsPolyTime k) (hu : IsPolyTime u) :
    IsPolyTime fun s => budgetRaw (k s) (u s) := by
  have hc := hu.comp polyCanonical
  exact (polyPair (polyPack (hk.comp NormalizeMachine.isPolyTime_normalizeNat) hc)
    (hc.comp (polyBlocks _ _ _))).comp isPolyTime_ssCheck

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := hx.comp f
  have q := (hx.comp a).comp f
  have r := ((hx.comp a).comp a).comp f
  have rows := (((hx.comp a).comp a).comp a).comp f
  have k := (((hx.comp a).comp a).comp a).comp a
  have t := hw.comp f
  have u := (((hw.comp a).comp a).comp a).comp a
  have hRow := polyFrameCountEq f a
  have hCols : IsPolyTime fun s => allF frameCountEq (firstFrame s) (afterFrame s) :=
    polyAllF hRow f a
  have hShape := combine Bool.and (polyFrameCountEq p rows) (combine Bool.and
    (polyAllF hRow q rows) (combine Bool.and (polyAllF hCols r rows) (polyNatLt (polyConst []) k)))
  have e := a.comp f
  have hPrice : IsPolyTime fun s =>
      priceRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyFrameAt ((e.comp a).comp a) (polyFrameAt ((e.comp a).comp f) (polyFrameAt (e.comp f) f))
  have hCost := polyAll2 (P := fun d v b => decide (decodeNat (priceRaw d v) = decodeNat b))
    (polyNatEq hPrice (a.comp a)) rows t (u.comp a)
  exact combine Bool.and hShape (combine Bool.and (polyAxis f p t ((hw.comp a).comp f))
    (combine Bool.and (polyAxis (a.comp f) q t (((hw.comp a).comp a).comp f))
      (combine Bool.and (polyAxis (a.comp a) r t ((((hw.comp a).comp a).comp a).comp f))
        (combine Bool.and hCost (polyBudget k u)))))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable ThreeDimensionalAssignmentInstance :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hl)) hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
    (polyDecodable_prod hl (polyDecodable_prod hl
      (polyDecodable_prod hl (polyDecodable_prod hn hl))))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (hi _ hx) (combine Bool.and (hc _ hw) (polyCheck hx hw))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **3-DIMENSIONAL ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalAssignment_mem_NP :
    threeDimensionalAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ThreeDimensionalAssignmentInstance) x with
  | none => simp [threeDimensionalAssignmentDec, hx, verify]
  | some i =>
    simp only [threeDimensionalAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hc⟩ := complete hi hf
      exact ⟨bitEncode c, by simpa using short hx hc,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
