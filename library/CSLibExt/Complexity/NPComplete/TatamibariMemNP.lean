/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Nodup

/-!
# TATAMIBARI belongs to NP

`tatamibari_mem_NP` proves membership for the bitstring language with binary grid dimensions
and an explicit clue list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Rect := ℕ × ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Rect
private abbrev Clue := ℕ × ℕ × ℕ
private abbrev Bits := List Bool
private abbrev bottom (a : Entry) := a.2.1 + a.2.2.2.1
private abbrev rightEdge (a : Entry) := a.2.2.1 + a.2.2.2.2
private abbrev clue (i : TatamibariInstance) (j : ℕ) := i.2.2.getD j (0, 0, 0)

private def Fits (m n : ℕ) (a : Entry) (t : Clue) : Prop :=
  bottom a ≤ m ∧ rightEdge a ≤ n ∧ InRect a.2 t.1 t.2.1 ∧ t.2.2 < 3 ∧
    (t.2.2 = 0 → a.2.2.2.2 = a.2.2.2.1) ∧ (t.2.2 = 1 → a.2.2.2.1 < a.2.2.2.2) ∧
    (t.2.2 = 2 → a.2.2.2.2 < a.2.2.2.1)

private def Covered (l : List Entry) (r c : ℕ) : Prop := ∃ a ∈ l, InRect a.2 r c

private def Compatible (a b : Entry) : Prop :=
  ∀ r c, InRect a.2 r c → InRect b.2 r c → a = b

private def Safe (a b c d : Entry) : Prop :=
  ¬ (a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ c.1 ≠ d.1 ∧
    ∃ p, IsRectCorner a.2 p ∧ IsRectCorner b.2 p ∧ IsRectCorner c.2 p ∧ IsRectCorner d.2 p)

private def Sample (i : TatamibariInstance) (l : List Entry) (r c : ℕ) : Prop :=
  r < i.1 → c < i.2.1 → Covered l r c

-- A certificate lists rectangles tagged with their clue indices. The tags must include zero
-- and be closed under successors below the clue count. Overlapping entries must coincide,
-- so checking that each contains its own clue also rules out repeated clue positions.
private structure Valid (i : TatamibariInstance) (l : List Entry) : Prop where
  start : ∃ a ∈ l, a.1 = 0
  origin : Covered l 0 0
  localChecks : ∀ a ∈ l, a.1 < i.2.2.length ∧ Fits i.1 i.2.1 a (clue i a.1) ∧
    (a.1 + 1 < i.2.2.length → ∃ b ∈ l, b.1 = a.1 + 1)
  pairs : ∀ a ∈ l, ∀ b ∈ l, Compatible a b ∧ Sample i l (bottom a) 0 ∧
    Sample i l 0 (rightEdge b) ∧ Sample i l (bottom a) (rightEdge b)
  corners : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, Safe a b c d

-- Even one rectangle can cover exponentially many cells. Instead of visiting them, test
-- intersections of rows just below a rectangle and columns just to the right of one,
-- including row and column zero. A first uncovered cell in row-major order would have
-- to be one of these intersections.
private theorem Valid.cover {i : TatamibariInstance} {l : List Entry} (v : Valid i l)
    (r c : ℕ) (hr : r < i.1) (hc : c < i.2.1) : Covered l r c := by
  induction r using Nat.strong_induction_on generalizing c with
  | ind r above =>
    induction c using Nat.strong_induction_on with
    | ind c left =>
      by_contra hole
      obtain ⟨e, he, -⟩ := v.start
      have row : ∃ a ∈ l, r = 0 ∨ r = bottom a := by
        by_cases h : r = 0
        · exact ⟨e, he, .inl h⟩
        obtain ⟨a, ha, hin⟩ := above (r - 1) (by omega) c (by omega) hc
        have hout : ¬ InRect a.2 r c := fun h => hole ⟨a, ha, h⟩
        exact ⟨a, ha, .inr (by unfold InRect at hin hout; unfold bottom; omega)⟩
      have col : ∃ b ∈ l, c = 0 ∨ c = rightEdge b := by
        by_cases h : c = 0
        · exact ⟨e, he, .inl h⟩
        obtain ⟨b, hb, hin⟩ := left (c - 1) (by omega) (by omega)
        have hout : ¬ InRect b.2 r c := fun h => hole ⟨b, hb, h⟩
        exact ⟨b, hb, .inr (by unfold InRect at hin hout; unfold rightEdge; omega)⟩
      obtain ⟨a, ha, ra⟩ := row
      obtain ⟨b, hb, cb⟩ := col
      obtain ⟨-, h₁, h₂, h₃⟩ := v.pairs a ha b hb
      apply hole
      rcases ra with rfl | rfl <;> rcases cb with rfl | rfl
      · exact v.origin
      · exact h₂ hr hc
      · exact h₁ hr hc
      · exact h₃ hr hc

private theorem Valid.sound {i : TatamibariInstance} {l : List Entry} (v : Valid i l) :
    WellFormed i ∧ TatamibariFeasible i := by
  classical
  have tags (j : ℕ) (hj : j < i.2.2.length) : ∃ R, (j, R) ∈ l := by
    induction j with
    | zero =>
      obtain ⟨⟨j, R⟩, h, e⟩ := v.start
      exact ⟨R, e ▸ h⟩
    | succ j ih =>
      obtain ⟨R, h⟩ := ih (by omega)
      obtain ⟨⟨k, T⟩, ht, e⟩ := (v.localChecks _ h).2.2 hj
      exact ⟨T, e ▸ ht⟩
  choose! rect mem using tags
  have fit (j) (hj : j < i.2.2.length) := (v.localChecks _ (mem j hj)).2.1
  have own (j) (hj : j < i.2.2.length) : InRect (rect j) (clue i j).1 (clue i j).2.1 :=
    (fit j hj).2.2.1
  have unique (j) (hj : j < i.2.2.length) (k) (hk : k < i.2.2.length) :
      InRect (rect j) (clue i k).1 (clue i k).2.1 ↔ k = j := by
    refine ⟨fun h => congrArg Prod.fst ((v.pairs _ (mem k hk) _ (mem j hj)).1 _ _
      (own k hk) h), ?_⟩
    rintro rfl
    exact own _ hj
  have bounds (j) (hj : j < i.2.2.length) :
      0 < (rect j).2.2.1 ∧ 0 < (rect j).2.2.2 ∧
      (rect j).1 + (rect j).2.2.1 ≤ i.1 ∧ (rect j).2.1 + (rect j).2.2.2 ≤ i.2.1 := by
    have h := own j hj
    unfold InRect at h
    exact ⟨by omega, by omega, (fit j hj).1, (fit j hj).2.1⟩
  constructor
  · obtain ⟨a, ha, _⟩ := v.start
    obtain ⟨h, w, m, n⟩ := bounds _ (v.localChecks a ha).1
    refine ⟨by omega, by omega, ?_, List.nodup_iff_injective_getElem.mpr ?_⟩
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      have h := own j hj
      have ht : (clue i j).2.2 < 3 := (fit j hj).2.2.2.1
      rw [clue, List.getD_eq_getElem _ _ hj] at h ht
      exact ⟨h.2.1.trans_le (fit j hj).1, h.2.2.2.trans_le (fit j hj).2.1, ht⟩
    · intro j k e
      have hj : j.val < i.2.2.length := by simpa using j.isLt
      have hk : k.val < i.2.2.length := by simpa using k.isLt
      simp only [List.getElem_map, Prod.mk.injEq] at e
      apply Fin.ext
      apply (unique k hk j hj).mp
      have h := own k hk
      simpa only [clue, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk,
        e.1, e.2] using h
  · refine ⟨rect, bounds, ?_, ?_, unique, fun j hj => (fit j hj).2.2.2.2, ?_⟩
    · intro j hj k hk ne r c h
      exact ne (congrArg Prod.fst ((v.pairs _ (mem j hj) _ (mem k hk)).1 r c h.1 h.2))
    · intro r hr c hc
      obtain ⟨a, ha, h⟩ := v.cover r c hr hc
      obtain ⟨hj, hf, -⟩ := v.localChecks a ha
      have e := (v.pairs a ha _ (mem a.1 hj)).1 _ _ hf.2.2.1 (own _ hj)
      have he : a.2 = rect a.1 := congrArg Prod.snd e
      exact ⟨a.1, hj, he ▸ h⟩
    · rintro ⟨p, s, card, hs, h⟩
      obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.mp card
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at hs h
      exact v.corners _ (mem a hs.1) _ (mem b hs.2.1) _ (mem c hs.2.2.1) _ (mem d hs.2.2.2)
        ⟨ab, ac, ad, bc, bd, cd, p, h⟩

private theorem complete {i : TatamibariInstance} (hw : WellFormed i) (hf : TatamibariFeasible i) :
    ∃ l, Valid i l ∧ l.length = i.2.2.length := by
  obtain ⟨rect, hb, hd, hc, ht, hs, h4⟩ := hf
  let l := (List.range i.2.2.length).map fun j => (j, rect j)
  have mem (j) (hj : j < i.2.2.length) : (j, rect j) ∈ l :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have cover (r c) : Sample i l r c := by
    intro hr hcol
    obtain ⟨j, hj, h⟩ := hc r hr c hcol
    exact ⟨_, mem j hj, h⟩
  obtain ⟨j, hj, -⟩ := hc 0 hw.1 0 hw.2.1
  refine ⟨l, ⟨⟨_, mem 0 (by omega), rfl⟩, cover 0 0 hw.1 hw.2.1, ?_, ?_, ?_⟩, by simp [l]⟩
  · simp only [l, List.forall_mem_map, List.mem_range]
    intro k hk
    have ht' : clue i k ∈ i.2.2 := by
      rw [clue, List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    exact ⟨hk, ⟨(hb k hk).2.2.1, (hb k hk).2.2.2, (ht k hk k hk).mpr rfl,
      (hw.2.2.1 _ ht').2.2, hs k hk⟩, fun h => ⟨_, mem _ h, rfl⟩⟩
  · simp only [l, List.forall_mem_map, List.mem_range]
    intro a ha b hb
    refine ⟨?_, cover _ _, cover _ _, cover _ _⟩
    intro r c h k
    obtain rfl : a = b := by_contra fun ne => hd a ha b hb ne r c ⟨h, k⟩
    rfl
  · simp only [l, List.forall_mem_map, List.mem_range]
    rintro a ha b hb c hc d hd ⟨ab, ac, ad, bc, bd, cd, p, h⟩
    apply h4
    refine ⟨p, {a, b, c, d}, Finset.card_eq_four.mpr ⟨a, b, c, d, ab, ac, ad, bc, bd, cd,
      rfl⟩, ?_, ?_⟩
    · simp [ha, hb, hc, hd]
    · simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using h

/-! ### Frame checks -/

private def readTriple (x : Bits) : Clue :=
  (decodeNat (firstFrame x), decodeNat (firstFrame (afterFrame x)),
    decodeNat (afterFrame (afterFrame x)))

private def unpack (s : Bits) : Entry :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    readTriple (afterFrame (afterFrame s)))

private theorem readTriple_eq {x : Bits} {t : Clue} (h : bitDecode x = some t) :
    readTriple x = t := by
  obtain ⟨r, u⟩ := decode_pair_fields h
  obtain ⟨c, k⟩ := decode_pair_fields u
  exact Prod.ext (Option.some.inj r) (Prod.ext (Option.some.inj c) (Option.some.inj k))

private theorem unpack_eq {x : Bits} {a : Entry} (h : bitDecode x = some a) : unpack x = a := by
  obtain ⟨j, u⟩ := decode_pair_fields h
  obtain ⟨r, v⟩ := decode_pair_fields u
  exact Prod.ext (Option.some.inj j) (Prod.ext (Option.some.inj r) (readTriple_eq v))

private def inside (a : Entry) (r c : ℕ) : Bool :=
  !(decide (r < a.2.1)) && (decide (r < bottom a) &&
    (!(decide (c < a.2.2.1)) && decide (c < rightEdge a)))

private theorem inside_iff (a : Entry) (r c : ℕ) : inside a r c = true ↔ InRect a.2 r c := by
  simp [inside, InRect, bottom, rightEdge]

private def fits (m n : ℕ) (a : Entry) (t : Clue) : Bool :=
  !(decide (m < bottom a)) && (!(decide (n < rightEdge a)) &&
    (inside a t.1 t.2.1 && (decide (t.2.2 < 3) &&
      ((!(decide (t.2.2 = 0)) || decide (a.2.2.2.2 = a.2.2.2.1)) &&
       ((!(decide (t.2.2 = 1)) || decide (a.2.2.2.1 < a.2.2.2.2)) &&
        (!(decide (t.2.2 = 2)) || decide (a.2.2.2.2 < a.2.2.2.1)))))))

private theorem fits_iff (m n : ℕ) (a : Entry) (t : Clue) : fits m n a t = true ↔ Fits m n a t := by
  simp [fits, Fits, inside_iff, or_iff_not_imp_left]

private def compatible (a b : Entry) : Bool :=
  (decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2.1 = b.2.2.1) &&
    decide (a.2.2.2.1 = b.2.2.2.1) && decide (a.2.2.2.2 = b.2.2.2.2)) ||
  !(decide (a.2.1 < bottom a) && decide (a.2.1 < bottom b) &&
    decide (b.2.1 < bottom a) && decide (b.2.1 < bottom b) &&
    decide (a.2.2.1 < rightEdge a) && decide (a.2.2.1 < rightEdge b) &&
    decide (b.2.2.1 < rightEdge a) && decide (b.2.2.1 < rightEdge b))

private theorem compatible_iff (a b : Entry) : compatible a b = true ↔ Compatible a b := by
  simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc, bottom, rightEdge]
  have eq : a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
      a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 := by
    rcases a with ⟨_, _, _, _, _⟩
    rcases b with ⟨_, _, _, _, _⟩
    simp
  rw [← eq]
  unfold Compatible InRect
  constructor
  · rintro (e | h) r c hr hc
    · exact e
    · exfalso; apply h; omega
  · intro h
    by_cases h' : a = b
    · exact .inl h'
    · right
      intro overlap
      exact h' (h (max a.2.1 b.2.1) (max a.2.2.1 b.2.2.1) (by omega) (by omega))

-- On each axis the common endpoint, if any, is one of the first interval's two ends.
private def shared (a a' b b' c c' d d' : ℕ) : Bool :=
  let hit (x : ℕ) := (decide (x = b) || decide (x = b')) &&
    (decide (x = c) || decide (x = c')) && (decide (x = d) || decide (x = d'))
  hit a || hit a'

private theorem shared_iff (a a' b b' c c' d d' : ℕ) : shared a a' b b' c c' d d' = true ↔
    ∃ x, (x = a ∨ x = a') ∧ (x = b ∨ x = b') ∧ (x = c ∨ x = c') ∧ (x = d ∨ x = d') := by
  simp only [shared, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    or_and_right, exists_or, exists_eq_left]

private def safe (a b c d : Entry) : Bool :=
  !( !decide (a.1 = b.1) && !decide (a.1 = c.1) && !decide (a.1 = d.1) &&
    !decide (b.1 = c.1) && !decide (b.1 = d.1) && !decide (c.1 = d.1) &&
    shared a.2.1 (bottom a) b.2.1 (bottom b) c.2.1 (bottom c) d.2.1 (bottom d) &&
    shared a.2.2.1 (rightEdge a) b.2.2.1 (rightEdge b) c.2.2.1 (rightEdge c)
      d.2.2.1 (rightEdge d))

private theorem safe_iff (a b c d : Entry) : safe a b c d = true ↔ Safe a b c d := by
  simp only [safe, Safe, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, shared_iff, and_assoc, ne_eq]
  congr! 7
  constructor
  · rintro ⟨⟨r, ar, br, cr, dr⟩, c', ac, bc, cc, dc⟩
    exact ⟨(r, c'), ⟨ar, ac⟩, ⟨br, bc⟩, ⟨cr, cc⟩, dr, dc⟩
  · rintro ⟨p, A, B, C, D⟩
    exact ⟨⟨p.1, A.1, B.1, C.1, D.1⟩, p.2, A.2, B.2, C.2, D.2⟩

private def hasTag (w : Bits) (j : ℕ) : Bool :=
  anyF (fun u s => decide ((unpack s).1 = decodeNat u)) (encodeNat j) w

private def covers (w : Bits) (r c : ℕ) : Bool :=
  anyF (fun u s => inside (unpack s) (decodeNat (firstFrame u)) (decodeNat (afterFrame u)))
    (delimit (encodeNat r) ++ encodeNat c) w

private def sample (x w : Bits) (r c : ℕ) : Bool :=
  !decide (r < decodeNat (firstFrame x)) ||
    (!decide (c < decodeNat (firstFrame (afterFrame x))) || covers w r c)

private def checkOne (u s : Bits) : Bool :=
  let x := firstFrame u
  let w := afterFrame u
  let l := afterFrame (afterFrame x)
  let a := unpack s
  frameLt (firstFrame s) l &&
    (fits (decodeNat (firstFrame x)) (decodeNat (firstFrame (afterFrame x))) a
      (readTriple (frameAt (firstFrame s) l)) &&
    (!frameLt (encodeNat (a.1 + 1)) l || hasTag w (a.1 + 1)))

private def checkTwo (u t : Bits) : Bool :=
  let a := unpack (firstFrame u)
  let b := unpack t
  let x := firstFrame (afterFrame u)
  let w := afterFrame (afterFrame u)
  compatible a b && (sample x w (bottom a) 0 &&
    (sample x w 0 (rightEdge b) && sample x w (bottom a) (rightEdge b)))

private def corners (w : Bits) : Bool :=
  allF (fun v a => allF (fun u b => allF (fun t c =>
    allF (fun p d => safe (unpack (firstFrame (afterFrame (afterFrame p))))
      (unpack (firstFrame (afterFrame p))) (unpack (firstFrame p)) (unpack d))
      (delimit c ++ t) (afterFrame (afterFrame t)))
    (delimit b ++ u) (afterFrame u)) (delimit a ++ v) v) w w

private def check (x w : Bits) : Bool :=
  hasTag w 0 && covers w 0 0 && allF checkOne (delimit x ++ w) w &&
    allF (fun u a => allF checkTwo (delimit a ++ u) (afterFrame u)) (delimit x ++ w) w &&
    corners w

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := TatamibariInstance) p.1).isSome &&
    (bitDecode (α := List Entry) p.2).isSome && check p.1 p.2

private theorem hasTag_iff {w : Bits} {l : List Entry} (hw : bitDecode w = some l) (j : ℕ) :
    hasTag w j = true ↔ ∃ a ∈ l, a.1 = j := by
  unfold hasTag
  rw [anyF_decode (Q := fun a => decide (a.1 = j)) hw
    (fun _ _ h => by rw [unpack_eq h, decode_encodeNat])]
  simp

private theorem covers_iff {w : Bits} {l : List Entry} (hw : bitDecode w = some l) (r c : ℕ) :
    covers w r c = true ↔ Covered l r c := by
  unfold covers
  rw [anyF_decode (Q := fun a => inside a r c) hw (fun _ _ h => by
    rw [unpack_eq h, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decode_encodeNat])]
  simp only [List.any_eq_true, inside_iff, Covered]

private theorem everyEntry {w u : Bits} {l : List Entry} (hw : bitDecode w = some l)
    {P : Bits → Bits → Bool} {Q : Entry → Prop}
    (h : ∀ s a, bitDecode s = some a → (P u s = true ↔ Q a)) :
    allF P u w = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hw
    (fun s a ha => Bool.eq_iff_iff.mpr ((h s a ha).trans decide_eq_true_iff.symm))]
  simp

private theorem check_iff {x w : Bits} {i : TatamibariInstance} {l : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) : check x w = true ↔ Valid i l := by
  obtain ⟨hm, hu⟩ := decode_pair_fields hx
  obtain ⟨hn, ht⟩ := decode_pair_fields hu
  have m : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have n : decodeNat (firstFrame (afterFrame x)) = i.2.1 := Option.some.inj hn
  simp only [check, Bool.and_eq_true, hasTag_iff hw, covers_iff hw, and_assoc]
  refine Iff.trans ?_ (show (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ Valid i l from
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩,
      fun h => ⟨h.start, h.origin, h.localChecks, h.pairs, h.corners⟩⟩)
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (everyEntry hw ?_)
    (and_congr (everyEntry hw ?_) ?_)))
  · intro s a h
    have j : decodeNat (firstFrame s) = a.1 := congrArg Prod.fst (unpack_eq h)
    simp only [checkOne, firstFrame_delimit, afterFrame_delimit, frameLt_decode ht, j, m, n,
      unpack_eq h, decode_encodeNat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, hasTag_iff hw, fits_iff]
    refine and_congr_right fun hj => ?_
    have h' := readTriple_eq (frameAt_decode ht (j := firstFrame s) (j.trans_lt hj))
    rw [h', clue, List.getD_eq_getElem _ _ hj]
    simp only [j]
  · intro s a h
    rw [afterFrame_delimit]
    refine everyEntry hw fun t b k => ?_
    simp only [checkTwo, firstFrame_delimit, afterFrame_delimit, unpack_eq h, unpack_eq k,
      compatible_iff, sample, m, n, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← imp_iff_not_or, covers_iff hw, Sample]
  · unfold corners
    refine everyEntry hw fun s a h => everyEntry hw fun t b k => ?_
    rw [afterFrame_delimit]
    refine everyEntry hw fun u c g => ?_
    simp only [afterFrame_delimit]
    refine everyEntry hw fun v d f => ?_
    simp only [firstFrame_delimit, afterFrame_delimit, unpack_eq h, unpack_eq k, unpack_eq g,
      unpack_eq f, safe_iff]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyBottom {s : Bits → Bits} (h : IsPolyTime s) :
    IsPolyTime fun u => encodeNat (bottom (unpack (s u))) := by
  have p := h.comp polyAfterFrame
  have q := (p.comp polyAfterFrame).comp polyAfterFrame
  exact polyEncodeAdd (p.comp polyFirstFrame) (q.comp polyFirstFrame)

private theorem polyRight {s : Bits → Bits} (h : IsPolyTime s) :
    IsPolyTime fun u => encodeNat (rightEdge (unpack (s u))) := by
  have p := (h.comp polyAfterFrame).comp polyAfterFrame
  exact polyEncodeAdd (p.comp polyFirstFrame) ((p.comp polyAfterFrame).comp polyAfterFrame)

private theorem polyInside {a r c : Bits → Bits} (ha : IsPolyTime a) (hr : IsPolyTime r)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => inside (unpack (a s)) (decodeNat (r s)) (decodeNat (c s)) := by
  have p := ha.comp polyAfterFrame
  simpa only [decode_encodeNat] using!
    combine Bool.and (polyNotB (polyNatLt hr (p.comp polyFirstFrame)))
    (combine Bool.and (polyNatLt hr (polyBottom ha)) (combine Bool.and
      (polyNotB (polyNatLt hc ((p.comp polyAfterFrame).comp polyFirstFrame)))
      (polyNatLt hc (polyRight ha))))

private theorem polyFits {m n a t : Bits → Bits} (hm : IsPolyTime m) (hn : IsPolyTime n)
    (ha : IsPolyTime a) (ht : IsPolyTime t) :
    IsPolyTime fun s => fits (decodeNat (m s)) (decodeNat (n s)) (unpack (a s))
      (readTriple (t s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have h := ((ha.comp g).comp g).comp g
  have k := (ht.comp g).comp g
  have sq := combine Bool.or (polyNotB (polyNatEq k (polyConst [])))
    (polyNatEq (h.comp g) (h.comp f))
  have wide := combine Bool.or (polyNotB (polyNatEq k (polyConst [true])))
    (polyNatLt (h.comp f) (h.comp g))
  have tall := combine Bool.or (polyNotB (polyNatEq k (polyConst [false, true])))
    (polyNatLt (h.comp g) (h.comp f))
  simpa only [decode_encodeNat] using!
    combine Bool.and (polyNotB (polyNatLt hm (polyBottom ha)))
    (combine Bool.and (polyNotB (polyNatLt hn (polyRight ha))) (combine Bool.and
      (polyInside ha (ht.comp f) ((ht.comp g).comp f)) (combine Bool.and
        (polyNatLt k (polyConst [true, true])) (combine Bool.and sq (combine Bool.and wide tall)))))

private theorem polyCompatible {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => compatible (unpack (a s)) (unpack (b s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have r := (ha.comp g).comp f
  have r' := (hb.comp g).comp f
  have c := ((ha.comp g).comp g).comp f
  have c' := ((hb.comp g).comp g).comp f
  have v := ((ha.comp g).comp g).comp g
  have v' := ((hb.comp g).comp g).comp g
  have eq := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (ha.comp f) (hb.comp f)) (polyNatEq r r')) (polyNatEq c c'))
    (polyNatEq (v.comp f) (v'.comp f))) (polyNatEq (v.comp g) (v'.comp g))
  have rows := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt r (polyBottom ha)) (polyNatLt r (polyBottom hb))) (polyNatLt r' (polyBottom ha)))
    (polyNatLt r' (polyBottom hb))
  have overlap := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and rows
    (polyNatLt c (polyRight ha))) (polyNatLt c (polyRight hb))) (polyNatLt c' (polyRight ha)))
    (polyNatLt c' (polyRight hb))
  simpa only [decode_encodeNat] using!
    combine Bool.or eq (polyNotB overlap)

private theorem polyShared {a a' b b' c c' d d' : Bits → Bits} (ha : IsPolyTime a)
    (ha' : IsPolyTime a') (hb : IsPolyTime b) (hb' : IsPolyTime b') (hc : IsPolyTime c)
    (hc' : IsPolyTime c') (hd : IsPolyTime d) (hd' : IsPolyTime d') :
    IsPolyTime fun s => shared (decodeNat (a s)) (decodeNat (a' s)) (decodeNat (b s))
      (decodeNat (b' s)) (decodeNat (c s)) (decodeNat (c' s)) (decodeNat (d s))
      (decodeNat (d' s)) := by
  have hit {x : Bits → Bits} (hx : IsPolyTime x) := combine Bool.and (combine Bool.and
    (combine Bool.or (polyNatEq hx hb) (polyNatEq hx hb'))
    (combine Bool.or (polyNatEq hx hc) (polyNatEq hx hc')))
    (combine Bool.or (polyNatEq hx hd) (polyNatEq hx hd'))
  exact combine Bool.or (hit ha) (hit ha')

private theorem polySafe {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => safe (unpack (a s)) (unpack (b s)) (unpack (c s)) (unpack (d s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have ne {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :=
    polyNotB (polyNatEq (hx.comp f) (hy.comp f))
  have distinct := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (ne ha hb) (ne ha hc)) (ne ha hd)) (ne hb hc)) (ne hb hd)) (ne hc hd)
  have rows := polyShared ((ha.comp g).comp f) (polyBottom ha) ((hb.comp g).comp f)
    (polyBottom hb) ((hc.comp g).comp f) (polyBottom hc) ((hd.comp g).comp f) (polyBottom hd)
  have col {x : Bits → Bits} (hx : IsPolyTime x) := ((hx.comp g).comp g).comp f
  have cols := polyShared (col ha) (polyRight ha) (col hb) (polyRight hb) (col hc) (polyRight hc)
    (col hd) (polyRight hd)
  simpa only [decode_encodeNat] using!
    polyNotB (combine Bool.and (combine Bool.and distinct rows) cols)

private theorem polyCorners {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => corners (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold corners
  apply polyAllF _ hw hw
  apply polyAllF _ (polyPack g f) f
  apply polyAllF _ (polyPack g f) (f.comp g)
  apply polyAllF _ (polyPack g f) ((f.comp g).comp g)
  exact polySafe (((f.comp g).comp g).comp f) ((f.comp g).comp f) (f.comp f) g

private theorem polyTag {w : Bits → Bits} {j : Bits → ℕ} (hw : IsPolyTime w)
    (hj : IsPolyTime fun s => encodeNat (j s)) : IsPolyTime fun s => hasTag (w s) (j s) := by
  unfold hasTag
  exact polyAnyF (P := fun u s => decide ((unpack s).1 = decodeNat u))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hj hw

private theorem polyCovers {w : Bits → Bits} {r c : Bits → ℕ} (hw : IsPolyTime w)
    (hr : IsPolyTime fun s => encodeNat (r s)) (hc : IsPolyTime fun s => encodeNat (c s)) :
    IsPolyTime fun s => covers (w s) (r s) (c s) := by
  unfold covers
  apply polyAnyF _ (polyPack hr hc) hw
  exact polyInside polyAfterFrame (polyFirstFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyAfterFrame)

private theorem polySample {x w : Bits → Bits} {r c : Bits → ℕ} (hx : IsPolyTime x)
    (hw : IsPolyTime w) (hr : IsPolyTime fun s => encodeNat (r s))
    (hc : IsPolyTime fun s => encodeNat (c s)) :
    IsPolyTime fun s => sample (x s) (w s) (r s) (c s) := by
  simpa only [decode_encodeNat] using!
    combine Bool.or (polyNotB (polyNatLt hr (hx.comp polyFirstFrame)))
    (combine Bool.or (polyNotB (polyNatLt hc ((hx.comp polyAfterFrame).comp polyFirstFrame)))
      (polyCovers hw hr hc))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have z : IsPolyTime fun _ : Bits => encodeNat 0 := polyConst _
  have one : IsPolyTime fun s => checkOne (firstFrame s) (afterFrame s) := by
    have i := f.comp f
    have l := (i.comp g).comp g
    have j := g.comp f
    have next : IsPolyTime fun s => encodeNat ((unpack (afterFrame s)).1 + 1) :=
      polyEncodeAdd j (polyConst [true])
    exact combine Bool.and (polyFrameLt j l) (combine Bool.and
      (polyFits (i.comp f) ((i.comp g).comp f) g (polyFrameAt j l))
      (combine Bool.or (polyNotB (polyFrameLt next l)) (polyTag (f.comp g) next)))
  have two : IsPolyTime fun s => checkTwo (firstFrame s) (afterFrame s) := by
    have i := (f.comp g).comp f
    have l := (f.comp g).comp g
    have r := polyBottom (f.comp f)
    have c := polyRight g
    exact combine Bool.and (polyCompatible (f.comp f) g) (combine Bool.and (polySample i l r z)
      (combine Bool.and (polySample i l z c) (polySample i l r c)))
  unfold check
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (polyTag hw z)
    (polyCovers hw z z)) (polyAllF one (polyPack hx hw) hw)) ?_) (polyCorners hw)
  apply polyAllF _ (polyPack hx hw) hw
  exact polyAllF two (polyPack g f) (f.comp g)

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have triple := polyDecodable_prod n (polyDecodable_prod n n)
  have input : PolyDecodable TatamibariInstance :=
    polyDecodable_prod n (polyDecodable_prod n (polyDecodable_list triple))
  have cert : PolyDecodable (List Entry) :=
    polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n triple))
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w)) (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Binary certificate bound -/

private theorem short {x : Bits} {i : TatamibariInstance} {l : List Entry}
    (hx : bitDecode x = some i) (v : Valid i l) (hl : l.length = i.2.2.length) :
    (bitEncode l).length ≤ 27 * (x.length + 1) ^ 2 := by
  obtain ⟨p, t, rfl, hm, ht⟩ := decoded_pair_parts hx
  obtain ⟨q, u, rfl, hn, hu⟩ := decoded_pair_parts ht
  have m : i.1.size ≤ p.length + 1 := by
    rw [← (Option.some.inj hm : decodeNat p = i.1)]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le p
  have n : i.2.1.size ≤ q.length + 1 := by
    rw [← (Option.some.inj hn : decodeNat q = i.2.1)]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le q
  have k : i.2.2.length ≤ u.length := decoded_list_length_le hu
  simp only [List.length_append, length_delimit]
  let N := 2 * p.length + 1 + (2 * q.length + 1 + u.length)
  have len : l.length ≤ N := by unfold N; omega
  have item (a) (ha : a ∈ l) : (bitEncode a).length ≤ 9 * (N + 1) + 4 := by
    obtain ⟨hj, ⟨hr, hc, -⟩, -⟩ := v.localChecks a ha
    unfold bottom at hr
    unfold rightEdge at hc
    have idx : a.1.size ≤ N := Nat.size_le.mpr ((hj.trans_le (hl ▸ len)).trans
      Nat.lt_two_pow_self)
    have r := Nat.size_le_size (show a.2.1 ≤ i.1 by omega)
    have h := Nat.size_le_size (show a.2.2.2.1 ≤ i.1 by omega)
    have c := Nat.size_le_size (show a.2.2.1 ≤ i.2.1 by omega)
    have w := Nat.size_le_size (show a.2.2.2.2 ≤ i.2.1 by omega)
    change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
      (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    unfold N at *
    omega
  apply (MaximumWeightConnectedSubgraph.length_encode_list_le _ l item).trans
  apply (Nat.mul_le_mul_right _ len).trans
  change N * _ ≤ 27 * (N + 1) ^ 2
  nlinarith

/-- **TATAMIBARI belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem tatamibari_mem_NP :
    tatamibariDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TatamibariInstance) x with
  | none => simp [tatamibariDec, hx, verify]
  | some i =>
    simp only [tatamibariDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l, v, hl⟩ := complete hw hf
      refine ⟨bitEncode l, short hx v hl, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode l)).mpr v
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h.1.2
      exact ((check_iff hx hl).mp h.2).sound

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
