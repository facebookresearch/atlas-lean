/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CarpentersRulerFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Max

/-!
# CARPENTER'S RULER FOLDING belongs to NP

Translate the lowest joint to zero. A certificate gives each joint's translated position and
repeats the length of the link ending there. One pass compares these lengths against the input;
a second pass compares the certificate with a shifted copy of itself. Thus the verifier only
needs binary addition and comparison on individual records, not a signed running sum.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def frames (bs : List Bits) := (bs.map delimit).flatten
private def pos (b : Bits) := decodeNat (firstFrame b)
private def link (b : Bits) := decodeNat (afterFrame b)
private def record (p l : ℕ) := delimit (encodeNat p) ++ encodeNat l

-- In the shifted copy only the terminal padding can have length zero; the first pass checks
-- every real incoming length. Pairing the last joint with the padding checks its position too.
private def advance (k a b : Bits) : Bool :=
  !decide (decodeNat k < pos a) && (decide (link b = 0) ||
    decide (pos a + link b = pos b) || decide (pos b + link b = pos a))

private def Walk (k a : Bits) (bs : List Bits) : Prop :=
  (((a :: bs).zip (bs ++ [[]])).all fun ab => advance k ab.1 ab.2) = true

private theorem walk_nil (k a : Bits) : Walk k a [] ↔ pos a ≤ decodeNat k := by
  simp [Walk, advance, link, decodeNat_eq_zero_iff]

private theorem walk_cons (k a b : Bits) (bs : List Bits) (h : 0 < link b) :
    Walk k a (b :: bs) ↔ pos a ≤ decodeNat k ∧
      (pos a + link b = pos b ∨ pos b + link b = pos a) ∧ Walk k b bs := by
  simp only [Walk, List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
  simp [advance, h.ne', and_assoc]

private def Inside (k p : ℕ) (ls : List ℕ) (ds : List Bool) : Prop :=
  ∀ j ≤ ls.length, 0 ≤ (p : ℤ) + jointPos ls ds j ∧ (p : ℤ) + jointPos ls ds j ≤ k

private theorem joint_succ (l : ℕ) (ls : List ℕ) (d : Bool) (ds : List Bool) (j : ℕ) :
    jointPos (l :: ls) (d :: ds) (j + 1) =
      (if d then (l : ℤ) else -(l : ℤ)) + jointPos ls ds j := by
  simp [jointPos]

private theorem directions {k a : Bits} {bs : List Bits}
    (hp : ∀ l ∈ bs.map link, 0 < l) (hw : Walk k a bs) :
    ∃ ds : List Bool, ds.length = bs.length ∧ Inside (decodeNat k) (pos a) (bs.map link) ds := by
  induction bs generalizing a with
  | nil =>
    have ha := (walk_nil _ _).mp hw
    exact ⟨[], rfl, by simp [Inside, jointPos, ha]⟩
  | cons b bs ih =>
    obtain ⟨ha, hab, ht⟩ := (walk_cons _ _ _ _ (hp _ (by simp))).mp hw
    obtain ⟨ds, hd, hi⟩ := ih (fun l hl => hp l (by simp [hl])) ht
    obtain ⟨d, he⟩ : ∃ d : Bool, (pos b : ℤ) =
        pos a + (if d then (link b : ℤ) else -(link b : ℤ)) := by
      rcases hab with h | h
      · exact ⟨true, by simp; omega⟩
      · exact ⟨false, by simp; omega⟩
    refine ⟨d :: ds, by simp [hd], ?_⟩
    rw [List.map_cons]
    intro j hj
    cases j with
    | zero => simp [jointPos, ha]
    | succ j =>
      have := hi j (Nat.le_of_succ_le_succ hj)
      rw [joint_succ]
      omega

-- Each record and its outer delimiter cost at most 6 * size(K) + 3 bits.
private theorem record_bound {p l K : ℕ} (hp : p ≤ K) (hl : l ≤ K) :
    (delimit (record p l)).length ≤ 6 * K.size + 3 := by
  simp only [record, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
  have := Nat.size_le_size hp
  have := Nat.size_le_size hl
  omega

private theorem make_walk {k a : Bits} {ls : List ℕ} {ds : List Bool}
    (hp : ∀ l ∈ ls, 0 < l) (hd : ds.length = ls.length)
    (hi : Inside (decodeNat k) (pos a) ls ds) :
    ∃ bs : List Bits, bs.map link = ls ∧ Walk k a bs ∧
      (frames bs).length ≤ ls.length * (6 * (decodeNat k).size + 3) := by
  have ha : pos a ≤ decodeNat k := by simpa [jointPos] using (hi 0 (by omega)).2
  induction ls generalizing ds a with
  | nil => exact ⟨[], rfl, (walk_nil _ _).mpr ha, by simp [frames]⟩
  | cons l ls ih =>
    cases ds with
    | nil => simp at hd
    | cons d ds =>
      let z : ℤ := pos a + (if d then (l : ℤ) else -(l : ℤ))
      have hz : 0 ≤ z ∧ z ≤ decodeNat k := by
        have h := hi (0 + 1) (by simp)
        rw [joint_succ] at h
        simpa [z, jointPos] using h
      let b := record z.toNat l
      have hpos : pos b = z.toNat := by simp [pos, b, record, decode_encodeNat]
      have hlink : link b = l := by simp [link, b, record, decode_encodeNat]
      have ht : Inside (decodeNat k) (pos b) ls ds := by
        intro j hj
        have h := hi (j + 1) (Nat.succ_le_succ hj)
        rw [joint_succ, ← add_assoc] at h
        rw [hpos, Int.toNat_of_nonneg hz.1]
        exact h
      obtain ⟨bs, hm, hw, hn⟩ := ih (fun m h => hp m (List.mem_cons_of_mem _ h))
        (Nat.succ.inj hd) ht (by omega)
      have hstep : pos a + link b = pos b ∨ pos b + link b = pos a := by
        rw [hpos, hlink]
        cases d <;> simp [z] at hz ⊢ <;> omega
      refine ⟨b :: bs, by simp [hm, hlink], (walk_cons _ _ _ _ ?_).mpr ⟨ha, hstep, hw⟩, ?_⟩
      · rw [hlink]; exact hp l List.mem_cons_self
      · have hb : (delimit b).length ≤ 6 * (decodeNat k).size + 3 :=
          record_bound (by omega) (by omega)
        change (delimit b ++ frames bs).length ≤ _
        rw [List.length_append, List.length_cons, Nat.succ_mul]
        omega

/-! ### Checking raw bit strings -/

private def matchesLink (_ l b : Bits) := decide (decodeNat l = link b) && !l.isEmpty

private def verify (p : Bits × Bits) : Bool :=
  let x := p.1
  let a := firstFrame p.2
  let r := afterFrame p.2
  let k := afterFrame x
  (bitDecode (α := CarpentersRulerFoldingInstance) x).isSome &&
    !(firstFrame x).isEmpty && !k.isEmpty && all2 matchesLink k (firstFrame x) r &&
    all2 advance k (delimit a ++ r) (r ++ delimit [])

private theorem polyAdvance : IsPolyTime fun s =>
    advance (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have ha := (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
  have hb := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hl := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have h := combine Bool.and (polyNotB (polyNatLt polyFirstFrame ha))
    (combine Bool.or (combine Bool.or (polyNatEq hl (polyConst []))
      (polyNatEq (polyEncodeAdd ha hl) hb)) (polyNatEq (polyEncodeAdd hb hl) ha))
  convert h using 2 with s
  simp only [advance, pos, link, Function.comp_apply, decode_encodeNat]
  rfl

private theorem verifier_time : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun t => [t]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hk := hx.comp polyAfterFrame
  have hl := hx.comp polyFirstFrame
  have hr := hw.comp polyAfterFrame
  have hy := polyAfterFrame.comp polyFirstFrame
  have hmatch := polyAll2 (P := matchesLink)
    (combine Bool.and (polyNatEq hy ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
      (polyNotB (hy.comp polyIsEmpty))) hk hl hr
  have hwalk := polyAll2 polyAdvance hk (polyPack (hw.comp polyFirstFrame) hr)
    (polyAppend hr (polyConst (delimit [])))
  have hdecode := polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hdecode _ hx) (polyNotB (hl.comp polyIsEmpty)))
    (polyNotB (hk.comp polyIsEmpty))) hmatch) hwalk) ?_
  intro p
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem matching (k : Bits) (xs bs : List Bits) :
    all2 matchesLink k (frames xs) (frames bs) = true ↔
      bs.map link = xs.map decodeNat ∧ ∀ l ∈ xs.map decodeNat, 0 < l := by
  unfold frames
  rw [all2_frames]
  induction xs generalizing bs with
  | nil => cases bs <;> simp
  | cons x xs ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq,
        List.forall_mem_cons] at ih ⊢
      have h : matchesLink k x b = true ↔ link b = decodeNat x ∧ 0 < decodeNat x := by
        simp only [matchesLink, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.isEmpty_eq_false_iff, Nat.pos_iff_ne_zero]
        exact and_congr eq_comm (not_congr (decodeNat_eq_zero_iff _).symm)
      rw [h]
      specialize ih bs
      tauto

private theorem verify_iff {x w : Bits} {i : CarpentersRulerFoldingInstance} {bs : List Bits}
    (hx : bitDecode x = some i) (hr : afterFrame w = frames bs) :
    verify (x, w) = true ↔ WellFormed i ∧ bs.map link = i.1 ∧
      Walk (afterFrame x) (firstFrame w) bs := by
  obtain ⟨hl, hk⟩ := decode_pair_fields hx
  rw [decode_list_nat] at hl
  obtain ⟨xs, hxs, he⟩ := Option.map_eq_some_iff.mp hl
  have hs : firstFrame x = frames xs := blocks_decode_sound hxs
  have hn : firstFrame x ≠ [] ↔ i.1 ≠ [] := by
    rw [hs, ← he]
    cases xs with
    | nil => simp [frames]
    | cons y ys =>
      have h : delimit y ≠ [] := by
        intro e
        have := congrArg List.length e
        simp [length_delimit] at this
      simp [frames, h]
  have hK : afterFrame x ≠ [] ↔ 0 < i.2 := by
    change some (decodeNat (afterFrame x)) = some i.2 at hk
    rw [← Option.some.inj hk, Nat.pos_iff_ne_zero]
    exact not_congr (decodeNat_eq_zero_iff _).symm
  have hm := matching (afterFrame x) xs bs
  rw [← hs, he] at hm
  have hw := all2_frames advance (afterFrame x) (firstFrame w :: bs) (bs ++ [[]])
  simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, decide_true, Bool.true_and] at hw
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, hn, hK, hr, hm, WellFormed]
  unfold frames Walk
  rw [hw]
  tauto

/-! ### Translating a folding and recovering directions -/

private theorem bounded_certificate {x : Bits} {i : CarpentersRulerFoldingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : RulerFoldingFeasible i) :
    ∃ w : Bits, w.length ≤ (x.length + 1) * (6 * (x.length + 1) + 3) ∧ verify (x, w) := by
  obtain ⟨ds, hd, hh⟩ := hf
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range (i.1.length + 1))
    (jointPos i.1 ds) (Finset.nonempty_range_iff.mpr (by omega))
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hz := hmin 0 (Finset.mem_range.mpr (by omega))
  rw [show jointPos i.1 ds 0 = 0 by simp [jointPos]] at hz
  let a := record (-jointPos i.1 ds m).toNat 0
  have ha : (pos a : ℤ) = -jointPos i.1 ds m := by
    simp only [pos, a, record, firstFrame_delimit, decode_encodeNat]
    omega
  have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
  have hi : Inside (decodeNat (afterFrame x)) (pos a) i.1 ds := by
    intro j hj
    have := hmin j (Finset.mem_range.mpr (by omega))
    have := hh j hj m hm'
    omega
  obtain ⟨bs, he, hb, hs⟩ := make_walk hw.2.1 hd hi
  refine ⟨delimit a ++ frames bs, ?_, ?_⟩
  · have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at hsize
    have hbnd := length_afterFrame_le x
    have h0 := hi 0 (by omega)
    simp only [jointPos, List.take_zero, List.sum_nil, add_zero] at h0
    have hfirst : (delimit a).length ≤ 6 * (decodeNat (afterFrame x)).size + 3 :=
      record_bound (by omega) (Nat.zero_le _)
    rw [List.length_append]
    refine le_trans (b := (i.1.length + 1) * (6 * (decodeNat (afterFrame x)).size + 3))
      (by rw [Nat.succ_mul]; omega) ?_
    exact Nat.mul_le_mul (Nat.succ_le_succ (decoded_fst_list_length_le hx)) (by omega)
  · apply (verify_iff hx (afterFrame_delimit a (frames bs))).mpr
    rw [firstFrame_delimit]
    exact ⟨hw, he, hb⟩

private theorem folding_of_verified {x w : Bits} {i : CarpentersRulerFoldingInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w)) : WellFormed i ∧ RulerFoldingFeasible i := by
  cases hr : undelimitBlocks (afterFrame w) with
  | none =>
    have h : all2 matchesLink (afterFrame x) (firstFrame x) (afterFrame w) = false := by
      cases e : undelimitBlocks (firstFrame x) <;> simp [all2, e, hr]
    simp [verify, h] at hv
  | some bs =>
    obtain ⟨hw, he, hb⟩ := (verify_iff hx (bs := bs) (blocks_decode_sound hr)).mp hv
    obtain ⟨ds, hd, hi⟩ := directions (by rw [he]; exact hw.2.1) hb
    have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    rw [hk, he] at hi
    refine ⟨hw, ds, by rw [← he, List.length_map, hd], ?_⟩
    intro j hj j' hj'
    have := (hi j hj).2
    have := (hi j' hj').1
    omega

/-- **CARPENTER'S RULER FOLDING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem carpentersRulerFolding_mem_NP :
    carpentersRulerFoldingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) * (Polynomial.C 6 * (Polynomial.X + 1) + Polynomial.C 3),
    verify, verifier_time, fun x => ?_⟩
  cases hx : bitDecode (α := CarpentersRulerFoldingInstance) x with
  | none => simp [carpentersRulerFoldingDec, hx, verify]
  | some i =>
    simp only [carpentersRulerFoldingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hn, hv⟩ := bounded_certificate hx hw hf
      exact ⟨w, by simpa using hn, hv⟩
    · rintro ⟨w, -, hv⟩
      exact folding_of_verified hx hv

end MetaMathlibExt.Complexity.NPComplete.CarpentersRulerFolding
