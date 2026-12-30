/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Step
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The clicks of the first half of the intended play

A set of pieces that is connected and touches no other tile of its color is removed by one click
(`move_pieces`). This gives the click on a stack, the click on the whites of a gadget whose two
gates are aligned, and the click on the white input unit when every gadget has lost its whites.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

/- A click removes a connected set of pieces that touches no other tile of its color. -/
theorem move_pieces (g : Pc → Bool) {p : ℕ × ℕ} {x0 : Pc} (hp : lab a T m P p = some x0)
    (hg0 : g x0 = true)
    (hconn : ∀ q x, lab a T m P q = some x → g x = true → InGroup (bd a T m P) p q)
    (hcl : ∀ q q' x y, lab a T m P q = some x → lab a T m P q' = some y →
      SameColorAdj (bd a T m P) q q' → g x = true → g y = true)
    (hsize : ∃ q x, q ≠ p ∧ lab a T m P q = some x ∧ g x = true) :
    Move (bd a T m P) ((bd a T m fun x => P x && !g x).filter fun col => !col.isEmpty) := by
  classical
  have hG : ∀ q, InGroup (bd a T m P) p q ↔ ∃ x, lab a T m P q = some x ∧ g x = true :=
    inGroup_iff_of_closed (G := fun q => ∃ x, lab a T m P q = some x ∧ g x = true) ⟨x0, hp, hg0⟩
      (fun q ⟨x, hx, hgx⟩ => hconn q x hx hgx) (fun q q' ⟨x, hx, hgx⟩ hadj => by
        have : (colorAt (bd a T m P) q').isSome := by rw [← hadj.2.1]; exact hadj.1
        rw [colorAt_bd] at this
        cases hl : lab a T m P q' with
        | none => rw [hl] at this; simp at this
        | some y => exact ⟨y, rfl, hcl q q' x y hx hl hadj hgx⟩)
  refine ⟨p, by rw [col_of_lab hp]; rfl, ?_, ?_⟩
  · obtain ⟨q, x, hq, hx, hgx⟩ := hsize
    exact ⟨q, hq, hconn q x hx hgx⟩
  · conv_rhs => unfold bd
    rw [click_two (fun q => decide (InGroup (bd a T m P) p q)) (fun q => decide_eq_true_iff.symm)]
    have key : ∀ (c : ℕ) (l : List Pc),
        (∀ r x, (l.filter P)[r]? = some x → lab a T m P (c, r) = some x) →
        keep ((l.filter P).map Pc.col) (fun r => !decide (InGroup (bd a T m P) p (c, r))) =
          (l.filter fun x => P x && !g x).map Pc.col := fun c l hl => by
      rw [keep_map (g := g) (fun r x hx => ?_), List.filter_filter]
      · congr 1
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      · refine Bool.eq_iff_iff.2 ?_
        rw [decide_eq_true_iff, hG]
        constructor
        · rintro ⟨y, hy, hgy⟩
          rw [hl r x hx] at hy
          rwa [Option.some.inj hy]
        · exact fun hgx => ⟨x, hl r x hx, hgx⟩
    rw [key 0 _ fun r x hx => hx, key 1 _ fun r x hx => hx]
    rfl

/- Boards with a base tile in both columns have no empty column. -/
theorem bd_filter (h : Val a T m P hL hR) (h1 : 0 < hL) (h2 : 0 < hR) :
    (bd a T m P).filter (fun col => !col.isEmpty) = bd a T m P := by
  refine List.filter_eq_self.2 fun col hc => ?_
  simp only [bd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have := row_bl h h1
    cases he : ((spL a T m).up m).filter P with
    | nil => simp [lab, he] at this
    | cons x l => simp
  · have := row_br h h2
    cases he : ((spR a T m).up m).filter P with
    | nil => simp [lab, he] at this
    | cons x l => simp

/- Only the pieces of the columns matter. -/
theorem bd_congr {P P' : Pc → Bool}
    (h : ∀ x, x ∈ (spL a T m).up m ∨ x ∈ (spR a T m).up m → P x = P' x) :
    bd a T m P = bd a T m P' := by
  unfold bd
  rw [List.filter_congr fun x hx => h x (.inl hx), List.filter_congr fun x hx => h x (.inr hx)]

namespace Spec

variable {C : Spec}

/- Pieces of lower gadgets lie below gadget `j`, the others do not. -/
theorem Ok.row_idx (h : C.Ok) (hj : j ≤ m) {r : ℕ} {y : Pc}
    (hr : ((C.up m).filter P)[r]? = some y) : r < C.r0 P j ↔ y.idx ≤ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : (C.up (j + d)).filter P = (C.up j).filter P ++
      (((List.range d).map (j + ·)).flatMap C.gad).filter P := by
    rw [up, List.range_add, List.flatMap_append, ← List.append_assoc, List.filter_append]; rfl
  rw [e] at hr
  constructor
  · intro hlt
    rw [List.getElem?_append_left hlt] at hr
    exact h.idx_up (List.mem_of_mem_filter (List.mem_of_getElem? hr))
  · intro hy
    by_contra hge
    rw [List.getElem?_append_right (by unfold r0 at hge; omega)] at hr
    obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter (List.mem_of_getElem? hr))
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    have := h.idx_gad hx
    omega

end Spec

/- Rows of a position, by the gadget of its piece. -/
theorem row_idxL (hj : j ≤ m) {r : ℕ} {y : Pc} (hr : lab a T m P (0, r) = some y) :
    r < (spL a T m).r0 P j ↔ y.idx ≤ j := (okL a T m).row_idx hj hr

theorem row_idxR (hj : j ≤ m) {r : ℕ} {y : Pc} (hr : lab a T m P (1, r) = some y) :
    r < (spR a T m).r0 P j ↔ y.idx ≤ j := (okR a T m).row_idx hj hr

/- **The whites of a gadget with aligned gates.** -/
theorem move_c (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) (hc : P (.c j) = true)
    (h1 : P (.gl j) = true) (h2 : P (.gr j) = true) (h3 : P (.ul j) = true) (h4 : P (.ur j) = true)
    (he : (spL a T m).r0 P j = (spR a T m).r0 P j) :
    Move (bd a T m P) ((bd a T m fun x => P x && !decide (x = .c j)).filter
      fun col => !col.isEmpty) := by
  have r1 : ∀ i < margin a.sum m + 1, lab a T m P (0, (spL a T m).r1 P j + i) = some (.c j) :=
    fun i hi => Spec.row_c1 (C := spL a T m) hj (h.cd j) hc hi
  have f1 := r2L (a := a) (T := T) (m := m) P j
  have f2 := r2R (a := a) (T := T) (m := m) P j
  have g1 := r3L (a := a) (T := T) (m := m) P j
  have g2 := r3R (a := a) (T := T) (m := m) P j
  have e1 := r1L (a := a) (T := T) (m := m) P j
  have e2 := r1R (a := a) (T := T) (m := m) P j
  have k1 := r0_succL h j
  have k2 := r0_succR h j
  rw [ite_eq_left hc] at f1 f2
  rw [ite_eq_left h3] at g1
  rw [ite_eq_left h4] at g2
  rw [ite_eq_left h1] at e1
  rw [ite_eq_left h2] at e2
  refine move_pieces (fun x => decide (x = .c j)) (r1 0 (Nat.succ_pos _)) (by simp)
    (fun q x hq hx => ?_) (fun q q' x y hq hq' hadj hx => ?_)
    ⟨_, _, ?_, r1 1 (by unfold margin; omega), by simp⟩
  · obtain rfl : x = .c j := by simpa using hx
    exact whole_c h hS hj (r1 0 (Nat.succ_pos _)) hq
  · obtain rfl : x = .c j := by simpa using hx
    have hcol := hadj.2.1
    rw [col_of_lab hq, col_of_lab hq'] at hcol
    have hy0 : y.col = 0 := (Option.some.inj hcol).symm
    -- the rows of the clicked whites
    have bq : (spL a T m).r0 P j + 3 ≤ q.2 ∧ q.2 < (spL a T m).r2 P j := by
      obtain ⟨c, r⟩ := q
      rcases c with _ | _ | c
      · have := Spec.loc_mid' (okL a T m) hj (h.cd j) (.inl rfl) hq
        simp only; omega
      · have := Spec.loc_mid' (okR a T m) hj (h.cd j) (.inl rfl) hq
        simp only; omega
      · simp [lab] at hq
    have hadj' := hadj.2.2
    -- a tile outside these rows and the two gates is too far away
    have far : (y.idx ≤ j → q'.2 < (spL a T m).r0 P j) ∧
        (¬ y.idx ≤ j + 1 → (spL a T m).r2 P j + 1 ≤ q'.2) := by
      obtain ⟨c, r⟩ := q'
      rcases c with _ | _ | c
      · refine ⟨fun hy => (row_idxL hj.le hq').2 hy, fun hy => ?_⟩
        have := (row_idxL (show j + 1 ≤ m from hj) hq').not.2 hy
        simp only; omega
      · refine ⟨fun hy => by have := (row_idxR hj.le hq').2 hy; simp only; omega, fun hy => ?_⟩
        have := (row_idxR (show j + 1 ≤ m from hj) hq').not.2 hy
        simp only; omega
      · simp [lab] at hq'
    rcases Nat.lt_trichotomy y.idx (j + 1) with hy | hy | hy
    · have := far.1 (by omega); omega
    · -- the same gadget
      cases y <;> simp only [Pc.idx, Pc.col, Nat.add_right_cancel_iff] at hy hy0 <;> try omega
      · subst hy; simp
      · subst hy
        exfalso
        obtain ⟨c, r⟩ := q'
        rcases c with _ | _ | c
        · have := (Spec.loc_s (okL a T m) hj (h.cd _) hq').1
          simp only at hadj'; omega
        · have := (Spec.loc_s (okR a T m) hj (h.cd _) hq').1
          simp only at hadj'; omega
        · simp [lab] at hq'
    · have := far.2 (by omega); omega
  · simp

/- The rows around a stack while the white input unit is there. -/
theorem around_st (h : Val a T m P hL hR) (hz : P .z = true) {i : ℕ} (hi : i < a.length)
    (hs : P (.st i) = true) : ∃ u, hR + (8 * a.sum + 1) ≤ u ∧
      u + 4 * a.getD i 0 < hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) ∧
      (∀ k < 4 * a.getD i 0, lab a T m P (1, u + k) = some (.st i)) ∧
      (∀ r, lab a T m P (1, r) = some (.st i) → u ≤ r ∧ r < u + 4 * a.getD i 0) ∧
      lab a T m P (1, u + 4 * a.getD i 0) = some .z ∧ lab a T m P (1, u - 1) = some .z := by
  obtain ⟨d, hd⟩ : ∃ d, a.length = i + 1 + d := ⟨a.length - i - 1, by omega⟩
  set R2 := ((List.range d).map (i + 1 + ·)).flatMap (stk a P) with hR2
  have e0 : (List.range a.length).flatMap (stk a P) = (List.range i).flatMap (stk a P) ++
      (runF P (.st i) (4 * a.getD i 0) ++ (runF P .z 1 ++ R2)) := by
    rw [hR2, hd, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, stk]
    simp only [List.append_assoc]
  have hl0 := length_stks (a := a) P
  rw [e0, ite_eq_left hz] at hl0
  simp only [List.length_append, length_runF, ite_eq_left hz, ite_eq_left hs] at hl0
  set A := (List.range hR).map Pc.br ++ (runF P .z (8 * a.sum + 1) ++
      (List.range i).flatMap (stk a P)) with hA
  have hAl : A.length = hR + (8 * a.sum + 1) + ((List.range i).flatMap (stk a P)).length := by
    rw [hA, List.length_append, List.length_append, length_runF, ite_eq_left hz, List.length_map,
      List.length_range]; omega
  have e : ((spR a T m).up m).filter P = A ++ (runF P (.st i) (4 * a.getD i 0) ++ (runF P .z 1 ++
        (R2 ++ (runF P .z (4 * T + margin a.sum m + 1) ++ gads (spR a T m) P m)))) := by
    rw [colR_eq h, e0, hA]; simp only [List.append_assoc]
  obtain ⟨u, s1, s2⟩ := split_st h hi
  -- identify the two descriptions of the run
  have row : ∀ k < 4 * a.getD i 0, lab a T m P (1, A.length + k) = some (.st i) := fun k hk => by
    change (((spR a T m).up m).filter P)[_]? = _
    rw [e, get_mid (by rw [length_runF, ite_eq_left hs]; exact hk), runF, ite_eq_left hs,
      List.getElem?_replicate, ite_eq_left hk]
  have loc : ∀ r, lab a T m P (1, r) = some (.st i) →
      A.length ≤ r ∧ r < A.length + 4 * a.getD i 0 := by
    intro r hr
    have b0 := s2 r hr
    have hpos : 0 < 4 * a.getD i 0 := by omega
    have b1 := s2 _ (row 0 hpos)
    have b2 := s2 _ (row (4 * a.getD i 0 - 1) (by omega))
    omega
  refine ⟨A.length, by omega, by omega, row, loc, ?_, ?_⟩
  · change (((spR a T m).up m).filter P)[_]? = _
    have := get_mid (A := A ++ runF P (.st i) (4 * a.getD i 0)) (M := runF P .z 1)
      (C := R2 ++ (runF P .z (4 * T + margin a.sum m + 1) ++ gads (spR a T m) P m)) (i := 0)
      (by rw [length_runF, ite_eq_left hz]; exact Nat.one_pos)
    rw [List.length_append, length_runF, ite_eq_left hs, List.append_assoc, ← e] at this
    exact this.trans (by rw [runF, ite_eq_left hz]; rfl)
  · change (((spR a T m).up m).filter P)[_]? = _
    rw [e, List.getElem?_append_left (by omega)]
    -- the last tile below the stack
    have hlast : A.getLast? = some .z := by
      rw [hA, List.getLast?_append, List.getLast?_append]
      have hz1 : (runF P .z (8 * a.sum + 1)).getLast? = some .z := by
        rw [runF, ite_eq_left hz, List.getLast?_replicate, ite_eq_right (by omega)]
      rcases i with _ | i
      · simp [hz1]
      · have : ((List.range (i + 1)).flatMap (stk a P)).getLast? = some .z := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, stk,
            List.getLast?_append, List.getLast?_append, runF, runF, ite_eq_left hz]
          rfl
        rw [this]; rfl
    rw [List.getLast?_eq_getElem?] at hlast
    exact hlast

/- **A stack.** -/
theorem move_st (h : Val a T m P hL hR) (hz : P .z = true) {i : ℕ} (hi : i < a.length)
    (hs : P (.st i) = true) (hpos : 0 < a.getD i 0) :
    Move (bd a T m P) ((bd a T m fun x => P x && !decide (x = .st i)).filter
      fun col => !col.isEmpty) := by
  obtain ⟨u, b1, b2, row, loc, up, dn⟩ := around_st h hz hi hs
  have hRst := Rst_le a P
  obtain ⟨-, e1, e2⟩ := h.z hz
  refine move_pieces (fun x => decide (x = .st i)) (row 0 (by omega)) (by simp)
    (fun q x hq hx => ?_) (fun q q' x y hq hq' hadj hx => ?_) ⟨_, _, ?_, row 1 (by omega), by simp⟩
  · obtain rfl : x = .st i := by simpa using hx
    exact whole_st h (row 0 (by omega)) hq
  · obtain rfl : x = .st i := by simpa using hx
    have hcol := hadj.2.1
    rw [col_of_lab hq, col_of_lab hq'] at hcol
    have hy1 : y.col = 1 := (Option.some.inj hcol).symm
    obtain ⟨r, rfl, -⟩ := st_right hq
    have br := loc r hq
    obtain ⟨c, s⟩ := q'
    have hadj' := hadj.2.2
    simp only at hadj'
    -- a neighbor in the column is in the stack or white
    have col : ∀ s, r + 1 = s ∨ s + 1 = r → lab a T m P (1, s) = some y → y = .st i := by
      intro s hs' hl
      rcases Nat.lt_or_ge s u with h1 | h1
      · rw [show s = u - 1 by omega, dn] at hl
        rw [← Option.some.inj hl] at hy1
        simp [Pc.col] at hy1
      · rcases Nat.lt_or_ge s (u + 4 * a.getD i 0) with h2 | h2
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [row k (by omega)] at hl
          exact (Option.some.inj hl).symm
        · rw [show s = u + 4 * a.getD i 0 by omega, up] at hl
          rw [← Option.some.inj hl] at hy1
          simp [Pc.col] at hy1
    rcases hadj' with ⟨rfl, hs'⟩ | ⟨rfl, hc | hc⟩
    · exact decide_eq_true (col s hs' hq')
    · obtain rfl : c = 2 := by omega
      simp [lab] at hq'
    · obtain rfl : c = 0 := by omega
      exfalso
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show hL + 8 * a.sum ≤ r by omega)
      have := row_in2 hz h (i := k) (by omega)
      rw [show hL + (8 * a.sum + k) = r by omega, hq'] at this
      rw [Option.some.inj this] at hy1
      simp [Pc.col] at hy1
  · simp

/- **The white input unit**, with the top right tile of the base, when no stacks and no whites of a
gadget are left and the first gadget still has its alternating reds. -/
theorem move_z (h : Val a T m P hL hR) (hS : a.sum = m * T) (hm : 0 < m) (hz : P .z = true)
    (hst : Rst a P = 0) (hc : ∀ j < m, P (.c j) = false) (hd : P (.d 0) = true) :
    Move (bd a T m P) ((bd a T m fun x => P x && !decide (x = .z ∨ x = .br (2 * m - 1))).filter
      fun col => !col.isEmpty) := by
  obtain ⟨-, e1, e2⟩ := h.z hz
  have z0 := r0L_zero h
  have z1 := r0R_zero h
  rw [ite_eq_left hz] at z0 z1
  have hTS : T ≤ a.sum := by rw [hS]; exact Nat.le_mul_of_pos_left _ hm
  have g1 := r3L (a := a) (T := T) (m := m) P 0
  have g2 := r3R (a := a) (T := T) (m := m) P 0
  rw [r2L, r1L, hc 0 hm, hd] at g1
  rw [r2R, r1R, hc 0 hm, hd] at g2
  simp only [Bool.false_eq_true, ↓reduceIte] at g1 g2
  have hΦ : 8 * a.sum + 16 ≤ margin a.sum m := by unfold margin; omega
  have p0 := row_in3 hz h (i := 0) (by omega)
  have p1 := row_in3 hz h (i := 1)
  have ptop := row_br h (r := 2 * m - 1) (by omega)
  have htop : InGroup (bd a T m P) (1, hR + 0) (1, 2 * m - 1) := by
    have := inGroup_up (B := bd a T m P) (c := 1) (r := 2 * m - 1) (x := 0) (by
      rw [col_of_lab ptop]
      simp only [Pc.col, ite_eq_right (show ¬ (2 * m - 1) % 2 = 0 by omega)]) (by
      rw [show 2 * m - 1 + 1 = hR + 0 by omega]; exact col_of_lab p0)
    rw [show 2 * m - 1 + 1 = hR + 0 by omega] at this
    exact inGroup_symm this
  -- where the clicked tiles are
  have loc : ∀ q x, lab a T m P q = some x → x = .z ∨ x = .br (2 * m - 1) →
      (2 * m ≤ q.2 ∧ q.2 < (spL a T m).r0 P 0 ∧ q.2 < (spR a T m).r0 P 0 + margin a.sum m) ∨
        q = (1, 2 * m - 1) := fun q x hq hx => by
    rcases hx with rfl | rfl
    · left
      obtain ⟨c, r⟩ := q
      rcases c with _ | _ | c
      · have := loc_zL hz h (.inl rfl) hq
        simp only; omega
      · have := loc_zR hz h hq
        simp only; omega
      · simp [lab] at hq
    · exact .inr (loc_br h hq).1
  refine move_pieces (fun x => decide (x = .z ∨ x = .br (2 * m - 1))) p0 (by simp)
    (fun q x hq hx => ?_) (fun q q' x y hq hq' hadj hx => ?_)
    ⟨_, _, ?_, ptop, by simp⟩
  · rcases (by simpa using hx : x = .z ∨ x = .br (2 * m - 1)) with rfl | rfl
    · exact whole_z hz h p0 hq
    · rw [(loc_br h hq).1]; exact htop
  · have hq2 := loc q x hq (by simpa using hx)
    have hcol := hadj.2.1
    have hxc : x.col = 0 := by
      rcases (by simpa using hx : x = .z ∨ x = .br (2 * m - 1)) with rfl | rfl
      · rfl
      · simp only [Pc.col, ite_eq_right (show ¬ (2 * m - 1) % 2 = 0 by omega)]
    rw [col_of_lab hq, col_of_lab hq', hxc] at hcol
    have hy0 : y.col = 0 := (Option.some.inj hcol).symm
    have hyP := present_of_lab hq'
    have hadj' := hadj.2.2
    refine decide_eq_true ?_
    -- a separator is out of reach
    have far : ∀ i < m, y = .s i → False := fun i hi hyi => by
      subst hyi
      obtain ⟨c, r⟩ := q'
      have hrow : (spL a T m).r3 P 0 ≤ r ∨ (spR a T m).r3 P 0 ≤ r := by
        rcases c with _ | _ | c
        · left
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact (Spec.loc_s (okL a T m) hi (h.cd 0) hq').1
          · have := (row_idxL (show 1 ≤ m by omega) hq').not.2 (by simp only [Pc.idx]; omega)
            have := r0_succL h 0
            simp only [Nat.zero_add] at this
            omega
        · right
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact (Spec.loc_s (okR a T m) hi (h.cd 0) hq').1
          · have := (row_idxR (show 1 ≤ m by omega) hq').not.2 (by simp only [Pc.idx]; omega)
            have := r0_succR h 0
            simp only [Nat.zero_add] at this
            omega
        · simp [lab] at hq'
      rcases hq2 with hq2 | rfl
      · simp only at hadj'; omega
      · simp only at hadj'; omega
    have hy : y ∈ (spL a T m).up m ∨ y ∈ (spR a T m).up m := by
      obtain ⟨c, r⟩ := q'
      rcases c with _ | _ | c
      · exact .inl (List.mem_of_mem_filter (List.mem_of_getElem? hq'))
      · exact .inr (List.mem_of_mem_filter (List.mem_of_getElem? hq'))
      · simp [lab] at hq'
    rcases hy with hy | hy
    · rcases names_left hy with ⟨r, rfl⟩ | rfl | rfl | ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
      · exfalso
        obtain ⟨rfl, hr⟩ := loc_bl h hq'
        have hr2 : r % 2 = 0 := by
          by_contra hr2; simp only [Pc.col, ite_eq_right hr2] at hy0; omega
        rcases hq2 with hq2 | rfl
        · simp only at hadj'; omega
        · simp only at hadj'; omega
      · exact .inl rfl
      · exact absurd hy0 (by simp [Pc.col])
      · exact absurd hy0 (by simp [Pc.col])
      · rw [hc i hi] at hyP; exact absurd hyP (by simp)
      · exact absurd hy0 (by simp [Pc.col])
      · exact absurd hy0 (by simp [Pc.col])
      · exact (far i hi rfl).elim
    · rcases names_right hy with ⟨r, rfl⟩ | rfl | ⟨i, -, rfl⟩ | ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
      · obtain ⟨rfl, hr⟩ := loc_br h hq'
        have hr2 : r % 2 = 1 := by
          by_contra hr2; simp only [Pc.col, ite_eq_left (show r % 2 = 0 by omega)] at hy0; omega
        have : r = 2 * m - 1 := by
          rcases hq2 with hq2 | rfl
          · simp only at hadj'; omega
          · simp only at hadj'; omega
        exact .inr (by rw [this])
      · exact .inl rfl
      · exact absurd hy0 (by simp [Pc.col])
      · exact absurd hy0 (by simp [Pc.col])
      · rw [hc i hi] at hyP; exact absurd hyP (by simp)
      · exact absurd hy0 (by simp [Pc.col])
      · exact absurd hy0 (by simp [Pc.col])
      · exact (far i hi rfl).elim
  · intro he
    simp only [Prod.mk.injEq, true_and] at he
    omega

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
