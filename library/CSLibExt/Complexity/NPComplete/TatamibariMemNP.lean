/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Nodup

/-!
# TATAMIBARI belongs to NP

`tatamibari_mem_NP` proves membership for the bitstring language with binary grid dimensions
and an explicit clue list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Rect := ℕ × ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Rect
private abbrev Clue := ℕ × ℕ × ℕ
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

/-! ### Checks on decoded rectangles -/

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
  decide (a = b) ||
  !(decide (a.2.1 < bottom a) && decide (a.2.1 < bottom b) &&
    decide (b.2.1 < bottom a) && decide (b.2.1 < bottom b) &&
    decide (a.2.2.1 < rightEdge a) && decide (a.2.2.1 < rightEdge b) &&
    decide (b.2.2.1 < rightEdge a) && decide (b.2.2.1 < rightEdge b))

private theorem compatible_iff (a b : Entry) : compatible a b = true ↔ Compatible a b := by
  simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc, bottom, rightEdge]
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

private def check (i : TatamibariInstance) (l : List Entry) : Bool :=
  let hasTag (j : ℕ) := l.any fun a => decide (a.1 = j)
  let covers (r c : ℕ) := l.any fun a => inside a r c
  let sample (r c : ℕ) := !decide (r < i.1) || (!decide (c < i.2.1) || covers r c)
  hasTag 0 && covers 0 0 &&
    (l.all fun a => decide (a.1 < i.2.2.length) && fits i.1 i.2.1 a (clue i a.1) &&
      (!decide (a.1 + 1 < i.2.2.length) || hasTag (a.1 + 1))) &&
    (l.all fun a => l.all fun b => compatible a b && sample (bottom a) 0 &&
      sample 0 (rightEdge b) && sample (bottom a) (rightEdge b)) &&
    (l.all fun a => l.all fun b => l.all fun c => l.all fun d => safe a b c d)

private theorem check_iff (i : TatamibariInstance) (l : List Entry) :
    check i l = true ↔ Valid i l := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, and_assoc,
    inside_iff, fits_iff, compatible_iff, safe_iff]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩,
    fun h => ⟨h.start, h.origin, h.localChecks, h.pairs, h.corners⟩⟩

private theorem polyCheck : PolyRaw (fun z : TatamibariInstance × List Entry => check z.1 z.2) := by
  simp only [check, fits, clue, inside, compatible, safe, shared, bottom, rightEdge]
  fun_prop

/-! ### Binary certificate bound -/

private theorem short {i : TatamibariInstance} {l : List Entry}
    (v : Valid i l) (hl : l.length = i.2.2.length) :
    (bitEncode l).length ≤ (bitEncode i).length * (4 * (bitEncode i).length + 1) := by
  have k := length_le_length_bitEncode i.2.2
  have len : l.length ≤ (bitEncode i).length := by
    simp only [length_bitEncode_prod]
    omega
  -- Each dimension bounds two fields of a rectangle, and the clue count bounds its tag.
  have item (a) (ha : a ∈ l) : (bitEncode a).length ≤ 2 * (bitEncode i).length := by
    obtain ⟨hj, ⟨hr, hc, -⟩, -⟩ := v.localChecks a ha
    unfold bottom at hr
    unfold rightEdge at hc
    have idx := size_le_self a.1
    have r := Nat.size_le_size (show a.2.1 ≤ i.1 by omega)
    have h := Nat.size_le_size (show a.2.2.2.1 ≤ i.1 by omega)
    have c := Nat.size_le_size (show a.2.2.1 ≤ i.2.1 by omega)
    have w := Nat.size_le_size (show a.2.2.2.2 ≤ i.2.1 by omega)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  exact (length_bitEncode_list_le item).trans (Nat.mul_le_mul len (by omega))

/-- **TATAMIBARI belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem tatamibari_mem_NP :
    tatamibariDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have dt := polyDecodable_prod dn (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list ct)))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dt)))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn ct)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dt)))
    (P := fun i => WellFormed i ∧ TatamibariFeasible i) (fun x => ?_) polyCheck
    (fun i l h => ((check_iff i l).mp h).sound)
    (Polynomial.X * (Polynomial.C 4 * Polynomial.X + 1)) ?_
  · cases h : bitDecode (α := TatamibariInstance) x <;> simp [tatamibariDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨l, v, hl⟩ := complete hw hf
    exact ⟨l, (check_iff i l).mpr v, by simpa using short v hl⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
