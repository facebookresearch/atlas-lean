/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Click
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# What one click can do

`Step P P'` collects the facts about one click that the counting argument uses: a unit is
separated from the next one only when the totals match (`Cert`), and a click that takes a white
base tile of the left column takes a separator, or the whites of a gadget whose separator is
already gone.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

/- The white unit just below gadget `j`. -/
def sep (j : ℕ) : Pc := if j = 0 then .z else .s (j - 1)

/- The totals match at gadget `j`. -/
def Cert (a : List ℕ) (T : ℕ) (P : Pc → Bool) (j : ℕ) : Prop :=
  (if P .z then T else 0) + Rst a P + T * Nsep P j = if P .b then a.sum else 0

theorem r0_succL (h : Val a T m P hL hR) (j : ℕ) : (spL a T m).r0 P (j + 1) =
    (spL a T m).r3 P j + if P (.s j) then (spL a T m).k4 j else 0 := Spec.r0_succ (h.cd j)

theorem r0_succR (h : Val a T m P hL hR) (j : ℕ) : (spR a T m).r0 P (j + 1) =
    (spR a T m).r3 P j + if P (.s j) then (spR a T m).k4 j else 0 := Spec.r0_succ (h.cd j)

/- The rows just below gadget `j` belong to the white unit below it. -/
theorem sepL (h : Val a T m P hL hR) (hj : j < m) (hs : P (sep j) = true) :
    margin a.sum m + 1 ≤ (spL a T m).r0 P j ∧ ∀ r, (spL a T m).r0 P j ≤ r + (margin a.sum m + 1) →
      r < (spL a T m).r0 P j → lab a T m P (0, r) = some (sep j) := by
  rcases j with _ | j
  · have hz : P .z = true := hs
    rw [r0L_zero h, ite_eq_left hz]
    refine ⟨by omega, fun r h1 h2 => ?_⟩
    have := row_in2 hz h (i := r - hL - 8 * a.sum) (by omega)
    rwa [show hL + (8 * a.sum + (r - hL - 8 * a.sum)) = r by omega] at this
  · have hs' : P (.s j) = true := hs
    rw [r0_succL h, ite_eq_left hs']
    have e1 := k4L a T m j
    refine ⟨by omega, fun r h1 h2 => ?_⟩
    have := Spec.row_s (C := spL a T m) (m := m) (j := j) (by omega) (h.cd j) hs'
      (i := r - (spL a T m).r3 P j) (by omega)
    rwa [show (spL a T m).r3 P j + (r - (spL a T m).r3 P j) = r by omega] at this

theorem sepR (h : Val a T m P hL hR) (hj : j < m) (hs : P (sep j) = true) :
    margin a.sum m + 1 ≤ (spR a T m).r0 P j ∧ ∀ r, (spR a T m).r0 P j ≤ r + (margin a.sum m + 1) →
      r < (spR a T m).r0 P j → lab a T m P (1, r) = some (sep j) := by
  rcases j with _ | j
  · have hz : P .z = true := hs
    rw [r0R_zero h, ite_eq_left hz]
    refine ⟨by omega, fun r h1 h2 => ?_⟩
    have := row_in4 hz h (i := r - (hR + (8 * a.sum + 1) + (4 * Rst a P + a.length))) (by omega)
    rwa [show hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) +
      (r - (hR + (8 * a.sum + 1) + (4 * Rst a P + a.length))) = r by omega] at this
  · have hs' : P (.s j) = true := hs
    rw [r0_succR h, ite_eq_left hs']
    have e1 := k4R a T m j
    refine ⟨by omega, fun r h1 h2 => ?_⟩
    have := Spec.row_s (C := spR a T m) (m := m) (j := j) (by omega) (h.cd j) hs'
      (i := r - (spR a T m).r3 P j) (by omega)
    rwa [show (spR a T m).r3 P j + (r - (spR a T m).r3 P j) = r by omega] at this

theorem sep_col (j : ℕ) : (sep j).col = 0 := by unfold sep; split_ifs <;> rfl

/- If the unit below gadget `j` and its whites are in different groups, the lower gate is closed. -/
theorem lower_closed (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m)
    (hs : P (sep j) = true) (hc : P (.c j) = true)
    (hn : ∀ q q', lab a T m P q = some (sep j) → lab a T m P q' = some (.c j) →
      ¬ InGroup (bd a T m P) q q') :
    (spR a T m).r0 P j ≤ (spL a T m).r0 P j + (m + 5) ∧
      (spL a T m).r0 P j ≤ (spR a T m).r0 P j + 3 := by
  obtain ⟨⟨n1, n2⟩, -⟩ := near h hS hj
  obtain ⟨u1, u2⟩ := sepL h hj hs
  obtain ⟨v1, v2⟩ := sepR h hj hs
  have e1 := r1L (a := a) (T := T) (m := m) P j
  have e2 := r1R (a := a) (T := T) (m := m) P j
  by_contra hcon
  have key := contact (B := bd a T m P) (u := (spL a T m).r0 P j) (v := (spR a T m).r0 P j)
    (p := if P (.gl j) then m + 5 else 0) (q := if P (.gr j) then 3 else 0)
      (K := margin a.sum m + 1)
    u1 v1 (Nat.succ_pos _)
    (fun r h1 h2 => by rw [col_of_lab (u2 r h1 h2), sep_col])
    (fun r h1 h2 => by rw [col_of_lab (v2 r h1 h2), sep_col])
    (fun r h1 h2 => by
      rw [← e1] at h1 h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact (unitC h hj hc).l1 i (by omega))
    (fun r h1 h2 => by
      rw [← e2] at h1 h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact (unitC h hj hc).r1 i (by omega))
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  obtain ⟨x, y, hx, hy, hxy⟩ := key
  refine hn x y ?_ ?_ hxy
  · obtain ⟨c, r⟩ := x
    simp only at hx
    rcases hx with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact u2 r h1 h2
    · exact v2 r h1 h2
  · obtain ⟨c, r⟩ := y
    simp only at hy
    rcases hy with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [← e1] at h1 h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact Spec.row_c1 (C := spL a T m) hj (h.cd j) hc (by simp only [spL]; omega)
    · rw [← e2] at h1 h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact Spec.row_c1 (C := spR a T m) hj (h.cd j) hc (by simp only [spR]; omega)

/- If the whites of gadget `j` and its separator are in different groups, the upper gate is
closed. -/
theorem upper_closed (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m)
    (hc : P (.c j) = true) (hs : P (.s j) = true)
    (hn : ∀ q q', lab a T m P q = some (.c j) → lab a T m P q' = some (.s j) →
      ¬ InGroup (bd a T m P) q q') :
    (spR a T m).r2 P j ≤ (spL a T m).r2 P j + 1 ∧ (spL a T m).r2 P j ≤ (spR a T m).r2 P j + 1 := by
  obtain ⟨-, -, ⟨n1, n2⟩, -⟩ := near h hS hj
  have e1 := r3L (a := a) (T := T) (m := m) P j
  have e2 := r3R (a := a) (T := T) (m := m) P j
  have f1 := r2L (a := a) (T := T) (m := m) P j
  have f2 := r2R (a := a) (T := T) (m := m) P j
  rw [ite_eq_left hc] at f1 f2
  have k1 := k4L a T m j
  have k2 := k4R a T m j
  -- the top rows of the whites
  have u2 : ∀ r, (spL a T m).r2 P j ≤ r + (margin a.sum m + 1) → r < (spL a T m).r2 P j →
      lab a T m P (0, r) = some (.c j) := fun r h1 h2 => by
    have := Spec.row_c3 (C := spL a T m) (m := m) (j := j) hj (h.cd j) hc
      (i := r - ((spL a T m).r1 P j + (3 * margin a.sum m + 2))) (by simp only [spL] at *; omega)
    rwa [show (spL a T m).k1 + (2 * (spL a T m).k2 + 1) = 3 * margin a.sum m + 2 by
      simp only [spL]; omega, show (spL a T m).r1 P j + (3 * margin a.sum m + 2) +
      (r - ((spL a T m).r1 P j + (3 * margin a.sum m + 2))) = r by omega] at this
  have v2 : ∀ r, (spR a T m).r2 P j ≤ r + (margin a.sum m + 1) → r < (spR a T m).r2 P j →
      lab a T m P (1, r) = some (.c j) := fun r h1 h2 => by
    have := Spec.row_c3 (C := spR a T m) (m := m) (j := j) hj (h.cd j) hc
      (i := r - ((spR a T m).r1 P j + (6 * margin a.sum m + 2 * m + 7)))
      (by simp only [spR] at *; omega)
    rwa [show (spR a T m).k1 + (2 * (spR a T m).k2 + 1) = 6 * margin a.sum m + 2 * m + 7 by
      simp only [spR]; omega, show (spR a T m).r1 P j + (6 * margin a.sum m + 2 * m + 7) +
      (r - ((spR a T m).r1 P j + (6 * margin a.sum m + 2 * m + 7))) = r by omega] at this
  have u3 : ∀ r, (spL a T m).r3 P j ≤ r → r < (spL a T m).r3 P j + (margin a.sum m + 1) →
      lab a T m P (0, r) = some (.s j) := fun r h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact Spec.row_s hj (h.cd j) hs (by omega)
  have v3 : ∀ r, (spR a T m).r3 P j ≤ r → r < (spR a T m).r3 P j + (margin a.sum m + 1) →
      lab a T m P (1, r) = some (.s j) := fun r h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact Spec.row_s hj (h.cd j) hs (by omega)
  by_contra hcon
  have key := contact (B := bd a T m P) (u := (spL a T m).r2 P j) (v := (spR a T m).r2 P j)
    (p := if P (.ul j) then 1 else 0) (q := if P (.ur j) then 1 else 0) (K := margin a.sum m + 1)
    (by omega) (by omega) (Nat.succ_pos _)
    (fun r h1 h2 => col_of_lab (u2 r h1 h2)) (fun r h1 h2 => col_of_lab (v2 r h1 h2))
    (fun r h1 h2 => by rw [← e1] at h1 h2; exact col_of_lab (u3 r h1 h2))
    (fun r h1 h2 => by rw [← e2] at h1 h2; exact col_of_lab (v3 r h1 h2))
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  obtain ⟨x, y, hx, hy, hxy⟩ := key
  refine hn x y ?_ ?_ hxy
  · obtain ⟨c, r⟩ := x
    simp only at hx
    rcases hx with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact u2 r h1 h2
    · exact v2 r h1 h2
  · obtain ⟨c, r⟩ := y
    simp only at hy
    rcases hy with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [← e1] at h1 h2; exact u3 r h1 h2
    · rw [← e2] at h1 h2; exact v3 r h1 h2

/- If the two columns have nearly the same height below gadget `j`, the totals match: they are
multiples of `M`, and four times their difference is less than `4M`. -/
theorem cert_of (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) {M : ℕ} (hMT : M ∣ T)
    (hMa : ∀ x ∈ a, M ∣ x) (hM : m * (m + 6) + 1 < 4 * M)
    (h1 : (spR a T m).r0 P j ≤ (spL a T m).r0 P j + (m + 5))
    (h2 : (spL a T m).r0 P j ≤ (spR a T m).r0 P j + (m + 6)) : Cert a T P j := by
  obtain ⟨E, hE, -, e⟩ := shift h hj
  have hjm : j * (m + 6) + (m + 6) ≤ m * (m + 6) := by
    calc j * (m + 6) + (m + 6) = (j + 1) * (m + 6) := by ring
      _ ≤ m * (m + 6) := Nat.mul_le_mul_right _ hj
  rw [abs_le] at hE
  have hE1 : -((j * (m + 6) : ℕ) : ℤ) ≤ E := by push_cast; exact hE.1
  have hE2 : E ≤ ((j * (m + 6) : ℕ) : ℤ) := by push_cast; exact hE.2
  have hTN' : (T : ℤ) * Nsep P j = ((T * Nsep P j : ℕ) : ℤ) := by push_cast; rfl
  rw [hTN'] at e
  have hR : M ∣ Rst a P := List.dvd_sum fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · rw [List.getD_eq_getElem _ _ (List.mem_range.1 hi)]
      exact hMa _ (List.getElem_mem _)
    · exact dvd_zero _
  have hSd : M ∣ a.sum := hS ▸ Dvd.dvd.mul_left hMT m
  have hNd : M ∣ T * Nsep P j := Dvd.dvd.mul_right hMT _
  obtain ⟨t, ht⟩ := hMT
  obtain ⟨r, hr⟩ := hR
  obtain ⟨s, hs⟩ := hSd
  obtain ⟨n, hn⟩ := hNd
  have d1 := h.d1
  have d2 := h.d2
  unfold Cert
  rw [hr, hn] at e ⊢
  rw [hs] at e ⊢
  -- the common factor
  have hk : ∃ k : ℤ, ((if P .z then (T : ℤ) else 0) + ((M * r : ℕ) : ℤ) -
      (if P .b then ((M * s : ℕ) : ℤ) else 0) + ((M * n : ℕ) : ℤ)) = M * k := by
    rw [ht]
    refine ⟨(if P .z then (t : ℤ) else 0) + r - (if P .b then (s : ℤ) else 0) + n, ?_⟩
    split_ifs <;> push_cast <;> ring
  obtain ⟨k, hk⟩ := hk
  rw [hk] at e
  have hk0 : k = 0 := by
    have b1 : (M : ℤ) * k < M := by
      by_contra hc
      omega
    have b2 : -(M : ℤ) < M * k := by
      by_contra hc
      omega
    have hMpos : (0 : ℤ) < M := by omega
    have c1 : k < 1 := by
      by_contra hc
      have : (M : ℤ) * 1 ≤ M * k := mul_le_mul_of_nonneg_left (by omega) hMpos.le
      omega
    have c2 : -1 < k := by
      by_contra hc
      have : (M : ℤ) * k ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) hMpos.le
      omega
    omega
  rw [hk0, mul_zero] at hk
  split_ifs at hk ⊢ <;> omega

theorem hL_le_r0 (h : Val a T m P hL hR) (j : ℕ) : hL ≤ (spL a T m).r0 P j := by
  induction j with
  | zero => rw [r0L_zero h]; omega
  | succ j ih => rw [r0_succL h, r3L, r2L, r1L]; omega

theorem hR_le_r0 (h : Val a T m P hL hR) (j : ℕ) : hR ≤ (spR a T m).r0 P j := by
  induction j with
  | zero => rw [r0R_zero h]; omega
  | succ j ih => rw [r0_succR h, r3R, r2R, r1R]; omega

/- A white group that holds a tile of the left column below the whites of gadget `j`, and a tile of
the separator above them, holds some of these whites. -/
theorem cross (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) (hc : P (.c j) = true)
    {r : ℕ} (hr : r < (spL a T m).r1 P j) (hw : colorAt (bd a T m P) (0, r) = some 0) {q : ℕ × ℕ}
    (hq : lab a T m P q = some (.s j)) (hg : InGroup (bd a T m P) (0, r) q) :
    ∃ q', lab a T m P q' = some (.c j) ∧ InGroup (bd a T m P) (0, r) q' := by
  by_contra hno
  push Not at hno
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := near h hS hj
  have f1 := r2L (a := a) (T := T) (m := m) P j
  have f2 := r2R (a := a) (T := T) (m := m) P j
  have g1 := r3L (a := a) (T := T) (m := m) P j
  have g2 := r3R (a := a) (T := T) (m := m) P j
  rw [ite_eq_left hc] at f1 f2
  -- a tile of the middle of the gadget is one of its whites, or red
  have key : ∀ q x, lab a T m P q = some x → x = .c j ∨ x = .d j →
      InGroup (bd a T m P) (0, r) q → False := fun q x hx hx' hg => by
    rcases hx' with rfl | rfl
    · exact hno q hx hg
    · have := (colorAt_eq_of_inGroup hg).trans hw
      rw [col_of_lab hx] at this
      simp [Pc.col] at this
  have ml : ∀ s, (spL a T m).r1 P j ≤ s → s < (spL a T m).r2 P j →
      ∃ x, lab a T m P (0, s) = some x ∧ (x = .c j ∨ x = .d j) := fun s h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i < ((spL a T m).midF P j).length := by
      rw [Spec.length_midF, ite_eq_left hc]; simp only [spL] at *; omega
    have e := Spec.row_mid (C := spL a T m) (P := P) hj (h.cd j) hi
    rw [List.getElem?_eq_getElem hi] at e
    exact ⟨_, e, Spec.mem_midF (List.getElem_mem hi)⟩
  have mr : ∀ s, (spR a T m).r1 P j ≤ s → s < (spR a T m).r2 P j →
      ∃ x, lab a T m P (1, s) = some x ∧ (x = .c j ∨ x = .d j) := fun s h1 h2 => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i < ((spR a T m).midF P j).length := by
      rw [Spec.length_midF, ite_eq_left hc]; simp only [spR] at *; omega
    have e := Spec.row_mid (C := spR a T m) (P := P) hj (h.cd j) hi
    rw [List.getElem?_eq_getElem hi] at e
    exact ⟨_, e, Spec.mem_midF (List.getElem_mem hi)⟩
  have := no_cross (u := (spL a T m).r1 P j) (u' := (spL a T m).r2 P j) (v := (spR a T m).r1 P j)
    (v' := (spR a T m).r2 P j) hg
    (fun s h1 h2 hg => by obtain ⟨x, hx, hx'⟩ := ml s h1 h2; exact key _ x hx hx' hg)
    (fun s h1 h2 hg => by obtain ⟨x, hx, hx'⟩ := mr s h1 h2; exact key _ x hx hx' hg)
    (by omega) (by omega) (by omega) (by omega) (fun _ _ => rfl) (.inl ⟨rfl, hr⟩)
  obtain ⟨c, s⟩ := q
  simp only at this
  rcases this with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have := (Spec.loc_s (okL a T m) hj (h.cd j) hq).1
    omega
  · have := (Spec.loc_s (okR a T m) hj (h.cd j) hq).1
    omega

/- When nothing is left between the right base and gadget `j`, what is left between the left base
and the gadget has at most `j` rows or at least `m + 5`. -/
theorem junk (h : Val a T m P hL hR) (hz : P .z = false) (hbig : m + 5 ≤ 4 * a.sum) (j : ℕ)
    (he : (spR a T m).r0 P j = hR) :
    (spL a T m).r0 P j ≤ hL + j ∨ hL + (m + 5) ≤ (spL a T m).r0 P j := by
  induction j with
  | zero =>
    rw [r0L_zero h, ite_eq_right (by simp [hz])]
    split_ifs <;> omega
  | succ j ih =>
    have e1 := hR_le_r0 h j
    have k := k4R a T m j
    rw [r0_succR h, r3R, r2R, r1R] at he
    have hs : P (.s j) = false := by
      cases hh : P (.s j) with
      | false => rfl
      | true => rw [hh] at he; simp only [↓reduceIte] at he; omega
    have hc : P (.c j) = false := by
      cases hh : P (.c j) with
      | false => rfl
      | true => rw [hh] at he; simp only [↓reduceIte] at he; omega
    have hd : P (.d j) = false := by
      cases hh : P (.d j) with
      | false => rfl
      | true => rw [hc, hh] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he; omega
    have hr : (spR a T m).r0 P j = hR := by omega
    have := ih hr
    have e2 := hL_le_r0 h j
    rw [r0_succL h, r3L, r2L, r1L, hs, hc, hd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/- The facts about one click used by the counting argument. -/
structure Step (a : List ℕ) (T m : ℕ) (P P' : Pc → Bool) (hL hL' : ℕ) : Prop where
  mono : ∀ x, P' x = true → P x = true
  le : hL' ≤ hL
  ge : hL ≤ hL' + 1
  lower : ∀ j < m, P (sep j) = true → P (.c j) = true → P' (sep j) ≠ P' (.c j) → Cert a T P j
  upper : ∀ j < m, P (.c j) = true → P (.s j) = true → P' (.c j) ≠ P' (.s j) → Cert a T P j
  below : hL' < hL → hL % 2 = 1 → ∀ j < m, P (.s j) = true → P' (.s j) = false → P (.c j) = true →
    P' (.c j) = false
  unit : hL' < hL → hL % 2 = 1 → ∃ j < m, (P (.s j) = true ∧ P' (.s j) = false) ∨
    (P (.c j) = true ∧ P' (.c j) = false ∧ P (.s j) = false)
  st_all : P .z = false → ∀ i < a.length, ∀ i' < a.length, P (.st i) = true → P' (.st i) = false →
    0 < a.getD i 0 → 0 < a.getD i' 0 → P' (.st i') = false

/- Every piece with at least one tile has a position. -/
theorem lab_c (h : Val a T m P hL hR) (hj : j < m) (hc : P (.c j) = true) :
    ∃ q, lab a T m P q = some (.c j) :=
  ⟨(0, _), Spec.row_c1 (C := spL a T m) (i := 0) hj (h.cd j) hc (Nat.succ_pos _)⟩

theorem lab_s (h : Val a T m P hL hR) (hj : j < m) (hs : P (.s j) = true) :
    ∃ q, lab a T m P q = some (.s j) :=
  ⟨(0, _), Spec.row_s (C := spL a T m) (i := 0) hj (h.cd j) hs (Nat.succ_pos _)⟩

theorem lab_st (h : Val a T m P hL hR) {i : ℕ} (hi : i < a.length) (hs : P (.st i) = true)
    (hpos : 0 < a.getD i 0) : ∃ q, lab a T m P q = some (.st i) := by
  obtain ⟨u, h1, -⟩ := split_st h hi
  exact ⟨(1, u + 0), h1 0 (by omega) hs⟩

/- **One click** has the properties listed in `Step`. -/
theorem step_aft (h : Val a T m P hL hR) (hS : a.sum = m * T) (hbig : m + 5 ≤ 4 * a.sum) {M : ℕ}
    (hMT : M ∣ T) (hMa : ∀ x ∈ a, M ∣ x) (hM : m * (m + 6) + 1 < 4 * M) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) {hL' : ℕ}
    (hle : hL' ≤ hL) (hge : hL ≤ hL' + 1) (htop : hL' < hL → InGroup (bd a T m P) p (0, hL - 1)) :
    Step a T m P (aft a T m P p) hL hL' := by
  -- two present pieces that go together or not at all
  have tog : ∀ {x y : Pc} {q q' : ℕ × ℕ}, lab a T m P q = some x → lab a T m P q' = some y →
      aft a T m P p x ≠ aft a T m P p y → ¬ InGroup (bd a T m P) q q' := by
    intro x y q q' hx hy hne hg
    refine hne (Bool.eq_iff_iff.2 ?_)
    rw [← not_iff_not, Bool.not_eq_true, Bool.not_eq_true, aft_eq h hS hp hx, aft_eq h hS hp hy]
    exact ⟨fun e => inGroup_trans e hg, fun e => inGroup_trans e (inGroup_symm hg)⟩
  have up : ∀ j < m, P (.c j) = true → P (.s j) = true →
      aft a T m P p (.c j) ≠ aft a T m P p (.s j) →
      (spR a T m).r2 P j ≤ (spL a T m).r2 P j + 1 ∧ (spL a T m).r2 P j ≤ (spR a T m).r2 P j + 1 :=
    fun j hj hc hs hne => upper_closed h hS hj hc hs fun q q' hq hq' => tog hq hq' hne
  refine ⟨fun x hx => aft_le hx, hle, hge, fun j hj hs hc hne => ?_, fun j hj hc hs hne => ?_,
    fun hlt hodd j hj hs hs' hc => ?_, fun hlt hodd => ?_, fun hz i hi i' hi' hs hs' h0 h0' => ?_⟩
  · obtain ⟨b1, b2⟩ := lower_closed h hS hj hs hc fun q q' hq hq' => tog hq hq' hne
    exact cert_of h hS hj hMT hMa hM b1 (by omega)
  · obtain ⟨b1, b2⟩ := up j hj hc hs hne
    rw [r2L, r2R, r1L, r1R, ite_eq_left hc, ite_eq_left hc] at b1 b2
    exact cert_of h hS hj hMT hMa hM (by split_ifs at b1 b2 <;> omega)
      (by split_ifs at b1 b2 <;> omega)
  · -- contiguity
    have hg := htop hlt
    have hw : colorAt (bd a T m P) (0, hL - 1) = some 0 := by
      rw [col_of_lab (row_bl h (by omega))]
      simp only [Pc.col, ite_eq_left (show (hL - 1) % 2 = 0 by omega)]
    obtain ⟨q, hq⟩ := lab_s h hj hs
    have hgq := (aft_eq h hS hp hq).1 hs'
    have e1 := hL_le_r0 h j
    obtain ⟨q', hq', hg'⟩ := cross h hS hj hc (r := hL - 1) (by rw [r1L]; omega) hw hq
      (inGroup_trans (inGroup_symm hg) hgq)
    exact aft_gone hq' (inGroup_trans hg hg')
  · -- the first tile above the base
    have hg := htop hlt
    have hw : colorAt (bd a T m P) (0, hL - 1) = some 0 := by
      rw [col_of_lab (row_bl h (by omega))]
      simp only [Pc.col, ite_eq_left (show (hL - 1) % 2 = 0 by omega)]
    have hz : P .z = false := by
      by_contra hz
      have := (h.z (by simpa using hz)).2.1
      omega
    obtain ⟨q, hq, hgq⟩ := exists_adj_of_inGroup hp hg
    have hcq : colorAt (bd a T m P) q = some 0 := by rw [← hq.2.1, hw]
    -- the tile `q` is the first one above the base of its column
    have hfirst : q = (0, hL) ∨ (q = (1, hR) ∧ hL = hR + 1) := by
      obtain ⟨c, s⟩ := q
      obtain ⟨-, -, hadj⟩ := hq
      simp only at hadj
      rcases hadj with ⟨rfl, e | e⟩ | ⟨rfl, e | e⟩
      · exact .inl (by ext <;> simp; omega)
      · rw [col_of_lab (row_bl h (r := s) (by omega))] at hcq
        simp only [Pc.col, ite_eq_right (show ¬ s % 2 = 0 by omega)] at hcq
        simp at hcq
      · obtain rfl : c = 1 := by omega
        rcases Nat.lt_or_ge (hL - 1) hR with e' | e'
        · rw [col_of_lab (row_br h e')] at hcq
          simp only [Pc.col, ite_eq_left (show (hL - 1) % 2 = 0 by omega)] at hcq
          simp at hcq
        · have := h.d1
          exact .inr ⟨by ext <;> simp; omega, by omega⟩
      · omega
    obtain ⟨x, hx⟩ : ∃ x, lab a T m P q = some x := by
      rw [colorAt_bd] at hcq
      cases hl : lab a T m P q with
      | none => rw [hl] at hcq; simp at hcq
      | some x => exact ⟨x, rfl⟩
    have hxP := present_of_lab hx
    have hxg := aft_gone hx hgq
    have hxc : x.col = 0 := by rw [col_of_lab hx] at hcq; exact Option.some.inj hcq
    -- it is a separator or the whites of a gadget
    have hname : ∃ j < m, x = .c j ∨ x = .s j := by
      rcases hfirst with rfl | ⟨rfl, -⟩
      · rcases names_left (List.mem_of_mem_filter (List.mem_of_getElem? (show
          (((spL a T m).up m).filter P)[hL]? = _ from hx))) with ⟨r, rfl⟩ | rfl | rfl |
          ⟨j, hj, rfl | rfl | rfl | rfl | rfl⟩
        · obtain ⟨e1, e2⟩ := loc_bl h hx
          simp only [Prod.mk.injEq, true_and] at e1
          omega
        · rw [hz] at hxP; exact absurd hxP (by simp)
        · exact absurd hxc (by simp [Pc.col])
        · exact absurd hxc (by simp [Pc.col])
        · exact ⟨j, hj, .inl rfl⟩
        · exact absurd hxc (by simp [Pc.col])
        · exact absurd hxc (by simp [Pc.col])
        · exact ⟨j, hj, .inr rfl⟩
      · rcases names_right (List.mem_of_mem_filter (List.mem_of_getElem? (show
          (((spR a T m).up m).filter P)[hR]? = _ from hx))) with ⟨r, rfl⟩ | rfl | ⟨i, -, rfl⟩ |
          ⟨j, hj, rfl | rfl | rfl | rfl | rfl⟩
        · obtain ⟨e1, e2⟩ := loc_br h hx
          simp only [Prod.mk.injEq, true_and] at e1
          omega
        · rw [hz] at hxP; exact absurd hxP (by simp)
        · exact absurd hxc (by simp [Pc.col])
        · exact absurd hxc (by simp [Pc.col])
        · exact ⟨j, hj, .inl rfl⟩
        · exact absurd hxc (by simp [Pc.col])
        · exact absurd hxc (by simp [Pc.col])
        · exact ⟨j, hj, .inr rfl⟩
    obtain ⟨j, hj, rfl | rfl⟩ := hname
    swap
    · exact ⟨j, hj, .inl ⟨hxP, hxg⟩⟩
    refine ⟨j, hj, ?_⟩
    cases hs : P (.s j) with
    | false => exact .inr ⟨hxP, hxg, rfl⟩
    | true =>
      cases hs' : aft a T m P p (.s j) with
      | false => exact .inl ⟨rfl, rfl⟩
      | true =>
        -- the whites alone, with the separator staying: the upper gate would be open
        exfalso
        obtain ⟨b1, b2⟩ := up j hj hxP hs (by rw [hxg, hs']; simp)
        have e1 := hL_le_r0 h j
        have e2 := hR_le_r0 h j
        have d1 := h.d1
        have d2 := h.d2
        rcases hfirst with rfl | ⟨rfl, hd⟩
        · have e3 := (Spec.loc_mid' (okL a T m) hj (h.cd j) (.inl rfl) hx).1
          rw [r2L, r2R, ite_eq_left hxP, ite_eq_left hxP] at b1 b2
          rw [r1L] at e3 b1 b2
          rw [r1R] at b1 b2
          split_ifs at b1 b2 e3 <;> omega
        · have e3 := (Spec.loc_mid' (okR a T m) hj (h.cd j) (.inl rfl) hx).1
          rw [r2L, r2R, ite_eq_left hxP, ite_eq_left hxP] at b1 b2
          rw [r1R] at e3 b1 b2
          rw [r1L] at b1 b2
          have e4 := junk h hz hbig j (by omega)
          split_ifs at b1 b2 e3 <;> omega
  · -- the stacks
    obtain ⟨q, hq⟩ := lab_st h hi hs h0
    have hg := (aft_eq h hS hp hq).1 hs'
    cases hP : P (.st i') with
    | false => simp [aft, hP]
    | true =>
      obtain ⟨q', hq'⟩ := lab_st h hi' hP h0'
      exact aft_gone hq' (inGroup_trans hg (stacks_together h hz hq hq'))

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
