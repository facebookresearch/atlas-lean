/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Input
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The state after a click

A click on the board of a state `P` leaves the board of a state `P'` that is again valid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

open Classical in
/- The pieces left after clicking `p`. -/
noncomputable def aft (a : List ℕ) (T m : ℕ) (P : Pc → Bool) (p : ℕ × ℕ) (x : Pc) : Bool :=
  P x && !decide (∃ q, lab a T m P q = some x ∧ InGroup (bd a T m P) p q)

theorem aft_le {p : ℕ × ℕ} {x : Pc} (h : aft a T m P p x = true) : P x = true := by
  simp only [aft, Bool.and_eq_true] at h; exact h.1

/- A piece with a tile in the clicked group is gone. -/
theorem aft_gone {p q : ℕ × ℕ} {x : Pc} (hq : lab a T m P q = some x)
    (hg : InGroup (bd a T m P) p q) : aft a T m P p x = false := by
  simp only [aft, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
  exact .inr ⟨q, hq, hg⟩

/- A piece that is gone had a tile in the clicked group. -/
theorem of_aft_gone {p : ℕ × ℕ} {x : Pc} (hx : P x = true) (h : aft a T m P p x = false) :
    ∃ q, lab a T m P q = some x ∧ InGroup (bd a T m P) p q := by
  simp only [aft, hx, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at h
  exact h

theorem aft_eq (h : Val a T m P hL hR) (hS : a.sum = m * T) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) {q : ℕ × ℕ} {x : Pc}
    (hq : lab a T m P q = some x) :
    aft a T m P p x = false ↔ InGroup (bd a T m P) p q := by
  refine ⟨fun hg => ?_, aft_gone hq⟩
  obtain ⟨q', hq', hg'⟩ := of_aft_gone (present_of_lab hq) hg
  exact whole h hS hp hq' hq hg'

/- The board after a click. -/
theorem click_bd (h : Val a T m P hL hR) (hS : a.sum = m * T) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) :
    click (bd a T m P) p = (bd a T m (aft a T m P p)).filter fun col => !col.isEmpty := by
  classical
  unfold bd
  rw [click_two (fun q => decide (InGroup (bd a T m P) p q)) (fun q => decide_eq_true_iff.symm)]
  have key : ∀ (c : ℕ) (l : List Pc),
      (∀ r x, (l.filter P)[r]? = some x → lab a T m P (c, r) = some x) →
      keep ((l.filter P).map Pc.col) (fun r => !decide (InGroup (bd a T m P) p (c, r))) =
        (l.filter (aft a T m P p)).map Pc.col := fun c l hl => by
    rw [keep_map (g := fun x => decide (∃ q, lab a T m P q = some x ∧ InGroup (bd a T m P) p q))
      (fun r x hx => ?_), List.filter_filter]
    · congr 1
      refine List.filter_congr fun x _ => ?_
      simp only [aft]
      exact Bool.and_comm _ _
    · have e := aft_eq h hS hp (hl r x hx)
      have hx' := present_of_lab (hl r x hx)
      simp only [aft, hx', Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at e
      exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; exact e.symm)
  rw [key 0 _ fun r x hx => hx, key 1 _ fun r x hx => hx]

/- The board starts with the two checkerboard columns of the base. -/
theorem bd_base (h : Val a T m P hL hR) :
    ∃ X Y, bd a T m P = [alt 0 1 hL ++ X, alt 1 0 hR ++ Y] := by
  have e1 : ((List.range hL).map Pc.bl).map Pc.col = alt 0 1 hL := by
    simp only [List.map_map, alt]; rfl
  have e2 : ((List.range hR).map Pc.br).map Pc.col = alt 1 0 hR := by
    simp only [List.map_map, alt]; rfl
  have f1 := congrArg (List.map Pc.col) (colL_eq h)
  have f2 := congrArg (List.map Pc.col) (colR_eq h)
  rw [List.map_append, e1] at f1
  rw [List.map_append, e2] at f2
  exact ⟨_, _, by unfold bd; rw [f1, f2]⟩

/- With the left prefix one higher, a click that takes the right top takes the left top. -/
theorem top_left_of_right (h : Val a T m P hL hR) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) (hd : hL = hR + 1) (h0 : 0 < hR)
    (hg : InGroup (bd a T m P) p (1, hR - 1)) : InGroup (bd a T m P) p (0, hL - 1) := by
  obtain ⟨X, Y, e⟩ := bd_base h
  rw [e] at hp hg ⊢
  obtain ⟨q, hq, hpq⟩ := exists_adj_of_inGroup hp hg
  obtain rfl := right_top_adj (by omega) hd h0 hq
  have hcol : colorAt [alt 0 1 hL ++ X, alt 1 0 hR ++ Y] (0, hR) =
      colorAt [alt 0 1 hL ++ X, alt 1 0 hR ++ Y] (1, hR) := by
    rw [← hq.2.1, colorAt_two_zero, alt_append_getElem? X (by omega), colorAt_two_one,
      alt_append_getElem? Y (by omega)]
    congr 1
    split_ifs <;> omega
  rw [show hL - 1 = hR by omega]
  exact hpq.tail ⟨by rw [← hq.2.1]; exact hq.1, hcol.symm, .inr ⟨rfl, .inr rfl⟩⟩

/- With the right prefix one higher, a click that takes the left top takes the right top. -/
theorem top_right_of_left (h : Val a T m P hL hR) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) (hd : hR = hL + 1) (h0 : 0 < hL)
    (hg : InGroup (bd a T m P) p (0, hL - 1)) : InGroup (bd a T m P) p (1, hR - 1) := by
  obtain ⟨X, Y, e⟩ := bd_base h
  rw [e] at hp hg ⊢
  obtain ⟨q, hq, hpq⟩ := exists_adj_of_inGroup hp hg
  obtain rfl := left_top_adj (by omega) hd h0 hq
  have hcol : colorAt [alt 0 1 hL ++ X, alt 1 0 hR ++ Y] (1, hL) =
      colorAt [alt 0 1 hL ++ X, alt 1 0 hR ++ Y] (0, hL) := by
    rw [← hq.2.1, colorAt_two_one, alt_append_getElem? Y (by omega), colorAt_two_zero,
      alt_append_getElem? X (by omega)]
    congr 1
    split_ifs <;> omega
  rw [show hR - 1 = hL by omega]
  exact hpq.tail ⟨by rw [← hq.2.1]; exact hq.1, hcol.symm, .inr ⟨rfl, .inl rfl⟩⟩

/- While the white input unit is there, the left top of the base touches no tile of its color. -/
theorem isol_top (h : Val a T m P hL hR) (hz : P .z = true) (hm : 0 < m) (q : ℕ × ℕ) :
    ¬ SameColorAdj (bd a T m P) (0, 2 * m - 1) q := by
  obtain ⟨-, e1, e2⟩ := h.z hz
  have hcol := col_of_lab (row_bl h (r := 2 * m - 1) (by omega))
  rintro ⟨-, he, hadj⟩
  rw [hcol] at he
  simp only [Pc.col, ite_eq_right (show ¬ (2 * m - 1) % 2 = 0 by omega)] at he
  obtain ⟨c, s⟩ := q
  simp only at hadj
  rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
  · have hzc : colorAt (bd a T m P) (0, hL) = some 0 := by
      rcases Nat.eq_zero_or_pos a.sum with h0 | h0
      · have := col_of_lab (row_in2 hz h (i := 0) (by omega))
        rwa [show hL + (8 * a.sum + 0) = hL by omega] at this
      · have := col_of_lab (row_in1 hz h (i := 0) (by omega))
        simpa [Pc.col] using this
    rw [show s = hL by omega, hzc] at he
    simp at he
  · rw [col_of_lab (row_bl h (r := s) (by omega))] at he
    simp only [Pc.col, ite_eq_left (show s % 2 = 0 by omega)] at he
    simp at he
  · obtain rfl : c = 1 := by omega
    rw [col_of_lab (row_br h (r := 2 * m - 1) (by omega))] at he
    simp only [Pc.col, ite_eq_right (show ¬ (2 * m - 1) % 2 = 0 by omega)] at he
    simp at he
  · omega

/- The state after a click is valid. -/
theorem val_aft (h : Val a T m P hL hR) (hS : a.sum = m * T) (hT : 0 < T) (hm : 0 < m) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) :
    ∃ hL' hR', Val a T m (aft a T m P p) hL' hR' ∧ hL' ≤ hL ∧ hL ≤ hL' + 1 ∧
      (hL' < hL → InGroup (bd a T m P) p (0, hL - 1)) := by
  classical
  have hSpos : 0 < a.sum := by rw [hS]; exact Nat.mul_pos hm hT
  obtain ⟨X, Y, e⟩ := bd_base h
  have h1 := h.d1
  have h2 := h.d2
  have hL2 := h.hL2
  have hR2 := h.hR2
  -- tiles below the tops stay
  have sl : ∀ r, r + 1 < hL → aft a T m P p (.bl r) = true := fun r hr => by
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    rw [aft_eq h hS hp (row_bl h (by omega))] at hc
    exact not_inGroup_of_isolated (e ▸ left_isolated (by omega) h1 hr) hp hc
  have sr : ∀ r, r + 1 < hR → aft a T m P p (.br r) = true := fun r hr => by
    by_contra hc
    simp only [Bool.not_eq_true] at hc
    rw [aft_eq h hS hp (row_br h (by omega))] at hc
    exact not_inGroup_of_isolated (e ▸ right_isolated (by omega) h2 hr) hp hc
  -- the new heights
  let kL := if 0 < hL ∧ InGroup (bd a T m P) p (0, hL - 1) then hL - 1 else hL
  let kR := if 0 < hR ∧ InGroup (bd a T m P) p (1, hR - 1) then hR - 1 else hR
  have hkL : ∀ r < 2 * m, aft a T m P p (.bl r) = decide (r < kL) := fun r hr => by
    rcases Nat.lt_or_ge r hL with hr' | hr'
    · rcases Nat.lt_or_ge (r + 1) hL with h3 | h3
      · rw [sl r h3]
        have : r < kL := by simp only [kL]; split_ifs <;> omega
        simp [this]
      · obtain rfl : r = hL - 1 := by omega
        have e1 := aft_eq h hS hp (row_bl h hr')
        by_cases hg : InGroup (bd a T m P) p (0, hL - 1)
        · rw [e1.2 hg]; simp only [kL, ite_eq_left (And.intro (show 0 < hL by omega) hg)]; simp
        · have : aft a T m P p (.bl (hL - 1)) = true := by
            by_contra hc; exact hg (e1.1 (by simpa using hc))
          rw [this]; simp only [kL, ite_eq_right (fun h : 0 < hL ∧ _ => hg h.2)]; simp [hr']
    · have : P (.bl r) = false := by rw [h.bl r hr]; simp [hr']
      have h3 : aft a T m P p (.bl r) = false := by simp [aft, this]
      rw [h3]
      have : ¬ r < kL := by simp only [kL]; split_ifs <;> omega
      simp [this]
  have hkR : ∀ r < 2 * m, aft a T m P p (.br r) = decide (r < kR) := fun r hr => by
    rcases Nat.lt_or_ge r hR with hr' | hr'
    · rcases Nat.lt_or_ge (r + 1) hR with h3 | h3
      · rw [sr r h3]
        have : r < kR := by simp only [kR]; split_ifs <;> omega
        simp [this]
      · obtain rfl : r = hR - 1 := by omega
        have e1 := aft_eq h hS hp (row_br h hr')
        by_cases hg : InGroup (bd a T m P) p (1, hR - 1)
        · rw [e1.2 hg]; simp only [kR, ite_eq_left (And.intro (show 0 < hR by omega) hg)]; simp
        · have : aft a T m P p (.br (hR - 1)) = true := by
            by_contra hc; exact hg (e1.1 (by simpa using hc))
          rw [this]; simp only [kR, ite_eq_right (fun h : 0 < hR ∧ _ => hg h.2)]; simp [hr']
    · have : P (.br r) = false := by rw [h.br r hr]; simp [hr']
      have h3 : aft a T m P p (.br r) = false := by simp [aft, this]
      rw [h3]
      have : ¬ r < kR := by simp only [kR]; split_ifs <;> omega
      simp [this]
  have cL : kL = hL ∨ (kL = hL - 1 ∧ 0 < hL ∧ InGroup (bd a T m P) p (0, hL - 1)) := by
    by_cases hg : 0 < hL ∧ InGroup (bd a T m P) p (0, hL - 1)
    · exact .inr ⟨ite_eq_left hg, hg⟩
    · exact .inl (ite_eq_right hg)
  have cR : kR = hR ∨ (kR = hR - 1 ∧ 0 < hR ∧ InGroup (bd a T m P) p (1, hR - 1)) := by
    by_cases hg : 0 < hR ∧ InGroup (bd a T m P) p (1, hR - 1)
    · exact .inr ⟨ite_eq_left hg, hg⟩
    · exact .inl (ite_eq_right hg)
  have dL : 0 < hL → InGroup (bd a T m P) p (0, hL - 1) → kL = hL - 1 := fun h0 hg =>
    ite_eq_left ⟨h0, hg⟩
  have dR : 0 < hR → InGroup (bd a T m P) p (1, hR - 1) → kR = hR - 1 := fun h0 hg =>
    ite_eq_left ⟨h0, hg⟩
  -- the left top stays while `z` or `b` does
  have htop : P .b = true → (P .z = true ∨ aft a T m P p .b = true) → kL = 2 * m := fun hb hor => by
    have hLm := h.b hb
    rcases cL with e1 | ⟨e1, h0, hg⟩
    · omega
    · exfalso
      cases hz : P .z with
      | true =>
        rw [hLm] at hg
        exact not_inGroup_of_isolated (isol_top h hz hm) hp hg
      | false =>
        have hb' : aft a T m P p .b = true := by
          rcases hor with h' | h'
          · rw [hz] at h'; exact absurd h' (by simp)
          · exact h'
        have r1 := col_of_lab (row_bl h (r := hL - 1) (by omega))
        have r2 := row_b h hz hb (i := 0) (by omega)
        have := aft_gone r2 (inGroup_trans hg (by
          have := inGroup_up (B := bd a T m P) (c := 0) (r := hL - 1) (x := 1) (by
            rw [r1]; simp only [Pc.col, ite_eq_right (show ¬ (hL - 1) % 2 = 0 by omega)]) (by
            rw [show hL - 1 + 1 = hL + 0 by omega]; exact col_of_lab r2)
          rwa [show hL - 1 + 1 = hL + 0 by omega] at this))
        rw [hb'] at this
        exact absurd this (by simp)
  refine ⟨kL, kR,
    ⟨hkL, hkR, by omega, by omega, ?_, ?_, fun j hc => ?_, fun hz' => ?_, fun hb' => ?_⟩,
    by omega, by omega, fun hlt => ?_⟩
  · rcases cL with e1 | ⟨e1, -⟩ <;> rcases cR with e2 | ⟨e2, h0, hg⟩ <;> try omega
    rcases Nat.lt_or_ge hR hL with h3 | h3
    · have := dL (by omega) (top_left_of_right h hp (by omega) h0 hg)
      omega
    · omega
  · rcases cR with e1 | ⟨e1, -⟩ <;> rcases cL with e2 | ⟨e2, h0, hg⟩ <;> try omega
    rcases Nat.lt_or_ge hL hR with h3 | h3
    · have := dR (by omega) (top_right_of_left h hp (by omega) h0 hg)
      omega
    · omega
  · have hcP := aft_le hc
    by_contra hd
    simp only [Bool.not_eq_true] at hd
    obtain ⟨q, hq, hg⟩ := of_aft_gone (h.cd j hcP) hd
    have hj : j < m := by
      have : Pc.d j ∈ (spL a T m).up m ∨ Pc.d j ∈ (spR a T m).up m := by
        obtain ⟨c, r⟩ := q
        rcases c with _ | _ | c
        · exact .inl (List.mem_of_mem_filter (List.mem_of_getElem? hq))
        · exact .inr (List.mem_of_mem_filter (List.mem_of_getElem? hq))
        · simp [lab] at hq
      rcases this with hx | hx
      · have := (okL a T m).idx_up hx; simp only [Pc.idx] at this; omega
      · have := (okR a T m).idx_up hx; simp only [Pc.idx] at this; omega
    exact not_inGroup_of_isolated (isol_d h hS hj hcP hq) hp hg
  · have hz := aft_le hz'
    obtain ⟨hb, e1, e2⟩ := h.z hz
    refine ⟨?_, htop hb (.inl hz), ?_⟩
    · by_contra hc
      simp only [Bool.not_eq_true] at hc
      obtain ⟨q, hq, hg⟩ := of_aft_gone hb hc
      exact not_inGroup_of_isolated (isol_b hz h hq) hp hg
    · rcases cR with e3 | ⟨e3, h0, hg⟩
      · omega
      · exfalso
        have r1 := col_of_lab (row_br h (r := hR - 1) (by omega))
        have r2 := row_in3 hz h (i := 0) (by omega)
        have := aft_gone r2 (inGroup_trans hg (by
          have := inGroup_up (B := bd a T m P) (c := 1) (r := hR - 1) (x := 0) (by
            rw [r1]; simp only [Pc.col, ite_eq_right (show ¬ (hR - 1) % 2 = 0 by omega)]) (by
            rw [show hR - 1 + 1 = hR + 0 by omega]; exact col_of_lab r2)
          rwa [show hR - 1 + 1 = hR + 0 by omega] at this))
        rw [hz'] at this
        exact absurd this (by simp)
  · exact htop (aft_le hb') (.inr hb')
  · rcases cL with e1 | ⟨-, -, hg⟩
    · omega
    · exact hg

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
