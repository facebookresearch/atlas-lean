/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.State
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A click removes whole pieces

In a state `P` of the play, all tiles of one piece lie in one group, except for the isolated red
tiles inside a white unit, which lie in no group that can be clicked.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

/- The piece at a position of the board of state `P`. -/
def lab (a : List ℕ) (T m : ℕ) (P : Pc → Bool) : ℕ × ℕ → Option Pc
  | (0, r) => (((spL a T m).up m).filter P)[r]?
  | (1, r) => (((spR a T m).up m).filter P)[r]?
  | _ => none

theorem colorAt_bd (q : ℕ × ℕ) : colorAt (bd a T m P) q = (lab a T m P q).map Pc.col := by
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · simp [bd, colorAt, lab]
  · simp [bd, colorAt, lab]
  · rfl

theorem col_of_lab {q : ℕ × ℕ} {x : Pc} (h : lab a T m P q = some x) :
    colorAt (bd a T m P) q = some x.col := by rw [colorAt_bd, h]; rfl

theorem present_of_lab {q : ℕ × ℕ} {x : Pc} (h : lab a T m P q = some x) : P x = true := by
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · exact List.of_mem_filter (List.mem_of_getElem? h)
  · exact List.of_mem_filter (List.mem_of_getElem? h)
  · simp [lab] at h

/- The shifts between the two columns stay below the margin. -/
theorem near (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) :
    ((spR a T m).r0 P j + 8 + (m + 6) ≤ (spL a T m).r0 P j + margin a.sum m ∧
      (spL a T m).r0 P j + 8 + (m + 6) ≤ (spR a T m).r0 P j + margin a.sum m) ∧
    ((spR a T m).r1 P j + 1 ≤ (spL a T m).r1 P j + margin a.sum m ∧
      (spL a T m).r1 P j + 1 ≤ (spR a T m).r1 P j + margin a.sum m) ∧
    ((spR a T m).r2 P j + 1 ≤ (spL a T m).r2 P j + margin a.sum m ∧
      (spL a T m).r2 P j + 1 ≤ (spR a T m).r2 P j + margin a.sum m) ∧
    ((spR a T m).r3 P j + 1 ≤ (spL a T m).r3 P j + margin a.sum m ∧
      (spL a T m).r3 P j + 1 ≤ (spR a T m).r3 P j + margin a.sum m) := by
  obtain ⟨E, hE, -, e⟩ := shift h hj
  have hN : Nsep P j ≤ j := by
    clear e hE hj
    induction j with
    | zero => simp [Nsep]
    | succ j ih => rw [Nsep_succ]; split_ifs <;> omega
  have hTN : T * Nsep P j + T ≤ a.sum := by
    rw [hS]
    calc T * Nsep P j + T = T * (Nsep P j + 1) := by ring
      _ ≤ T * m := Nat.mul_le_mul_left _ (by omega)
      _ = m * T := Nat.mul_comm _ _
  have hjm : j * (m + 6) + (m + 6) ≤ m * (m + 6) := by
    calc j * (m + 6) + (m + 6) = (j + 1) * (m + 6) := by ring
      _ ≤ m * (m + 6) := Nat.mul_le_mul_right _ hj
  have hR := Rst_le a P
  have hd1 := h.d1
  have hd2 := h.d2
  have hcd := h.cd j
  rw [abs_le] at hE
  have hE1 : -((j * (m + 6) : ℕ) : ℤ) ≤ E := by push_cast; exact hE.1
  have hE2 : E ≤ ((j * (m + 6) : ℕ) : ℤ) := by push_cast; exact hE.2
  have hTN' : (T : ℤ) * Nsep P j = ((T * Nsep P j : ℕ) : ℤ) := by push_cast; rfl
  rw [hTN'] at e
  have key : ((spR a T m).r0 P j + 8 + (m + 6) ≤ (spL a T m).r0 P j + margin a.sum m ∧
      (spL a T m).r0 P j + 8 + (m + 6) ≤ (spR a T m).r0 P j + margin a.sum m) := by
    have hm : margin a.sum m = 8 * a.sum + m * (m + 6) + 16 := rfl
    rw [hm]
    generalize T * Nsep P j = x at *
    generalize j * (m + 6) = y at *
    generalize m * (m + 6) = w at *
    split_ifs at e <;> omega
  refine ⟨key, ?_, ?_, ?_⟩
  · rw [r1L, r1R]; split_ifs <;> omega
  · rw [r2L, r2R, r1L, r1R]
    cases hc : P (.c j) with
    | true => simp only [↓reduceIte]; split_ifs <;> omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · rw [r3L, r3R, r2L, r2R, r1L, r1R]
    cases hc : P (.c j) with
    | true => simp only [↓reduceIte]; split_ifs <;> omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/- The white unit of a gadget, as rows of the board. -/
theorem unitC (h : Val a T m P hL hR) (hj : j < m) (hc : P (.c j) = true) :
    UnitC (bd a T m P) ((spL a T m).r1 P j) ((spR a T m).r1 P j) (margin a.sum m) m where
  l1 i hi := col_of_lab (q := (0, _)) (Spec.row_c1 hj (h.cd j) hc hi)
  l2 i hi := by
    have := col_of_lab (q := (0, _)) (Spec.row_c2 (C := spL a T m) hj (h.cd j) hc hi)
    rw [show (spL a T m).k1 = margin a.sum m + 1 from rfl] at this
    rw [this]; split_ifs <;> rfl
  l3 i hi := by
    have := col_of_lab (q := (0, _)) (Spec.row_c3 (C := spL a T m) hj (h.cd j) hc hi)
    rwa [show (spL a T m).k1 + (2 * (spL a T m).k2 + 1) = 3 * margin a.sum m + 2 by
      simp only [spL]; omega] at this
  r1 i hi := col_of_lab (q := (1, _)) (Spec.row_c1 hj (h.cd j) hc hi)
  r2 i hi := by
    have := col_of_lab (q := (1, _)) (Spec.row_c2 (C := spR a T m) (i := i) hj (h.cd j) hc
      (by simp only [spR]; omega))
    rw [show (spR a T m).k1 = 4 * margin a.sum m + 2 from rfl] at this
    rw [this]; split_ifs <;> rfl
  r3 i hi := by
    have := col_of_lab (q := (1, _)) (Spec.row_c3 (C := spR a T m) hj (h.cd j) hc hi)
    rwa [show (spR a T m).k1 + (2 * (spR a T m).k2 + 1) = 6 * margin a.sum m + 2 * m + 7 by
      simp only [spR]; omega] at this

/- The names in the two columns. -/
theorem names_left {x : Pc} (hx : x ∈ (spL a T m).up m) :
    (∃ r, x = .bl r) ∨ x = .z ∨ x = .b ∨
      ∃ j < m, x = .gl j ∨ x = .c j ∨ x = .d j ∨ x = .ul j ∨ x = .s j := by
  simp only [Spec.up, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with hx | ⟨j, hj, hx⟩
  · simp only [spL, inL, List.mem_append, List.mem_map, List.mem_replicate] at hx
    rcases hx with ⟨r, -, rfl⟩ | hx | ⟨-, rfl⟩
    · exact .inl ⟨r, rfl⟩
    · rcases mem_altG hx with rfl | rfl <;> simp
    · simp
  · refine .inr (.inr (.inr ⟨j, hj, ?_⟩))
    simp only [Spec.gad, Spec.mid, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ((⟨-, rfl⟩ | (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩
    · exact .inl rfl
    · simp
    · rcases mem_altG hx with rfl | rfl <;> simp
    · simp
    · exact .inr (.inr (.inr (.inl rfl)))
    · simp

theorem names_right {x : Pc} (hx : x ∈ (spR a T m).up m) :
    (∃ r, x = .br r) ∨ x = .z ∨ (∃ i < a.length, x = .st i) ∨
      ∃ j < m, x = .gr j ∨ x = .c j ∨ x = .d j ∨ x = .ur j ∨ x = .s j := by
  simp only [Spec.up, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with hx | ⟨j, hj, hx⟩
  · simp only [spR, inR, List.mem_append, List.mem_map, List.mem_replicate, List.mem_flatMap,
      List.mem_singleton, List.mem_range] at hx
    rcases hx with ⟨r, -, rfl⟩ | (⟨-, rfl⟩ | ⟨i, hi, ⟨-, rfl⟩ | rfl⟩) | ⟨-, rfl⟩
    · exact .inl ⟨r, rfl⟩
    · simp
    · exact .inr (.inr (.inl ⟨i, hi, rfl⟩))
    · simp
    · simp
  · refine .inr (.inr (.inr ⟨j, hj, ?_⟩))
    simp only [Spec.gad, Spec.mid, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ((⟨-, rfl⟩ | (⟨-, rfl⟩ | hx) | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩
    · exact .inl rfl
    · simp
    · rcases mem_altG hx with rfl | rfl <;> simp
    · simp
    · exact .inr (.inr (.inr (.inl rfl)))
    · simp

/- Any two white tiles of a unit `c j` lie in one group. -/
theorem whole_c (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) {q q' : ℕ × ℕ}
    (hq : lab a T m P q = some (.c j)) (hq' : lab a T m P q' = some (.c j)) :
    InGroup (bd a T m P) q q' := by
  have hc := present_of_lab hq
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := near h hS hj
  obtain ⟨u1, u2⟩ := (unitC h hj hc).conn (by omega) (by omega)
  have key : ∀ q, lab a T m P q = some (.c j) →
      InGroup (bd a T m P) q (0, (spL a T m).r1 P j) := fun q hq => by
    have hcol := col_of_lab hq
    obtain ⟨c, r⟩ := q
    rcases c with _ | _ | c
    · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okL a T m) hj (h.cd j) (.inl rfl) hq
      rw [r2L, ite_eq_left hc] at b2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b1
      exact u1 i (by omega) hcol
    · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okR a T m) hj (h.cd j) (.inl rfl) hq
      rw [r2R, ite_eq_left hc] at b2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b1
      exact u2 i (by omega) hcol
    · simp [lab] at hq
  exact inGroup_trans (key q hq) (inGroup_symm (key q' hq'))

/- The red tiles inside a white unit touch no red tile. -/
theorem isol_d (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) (hc : P (.c j) = true)
    {q : ℕ × ℕ} (hq : lab a T m P q = some (.d j)) (q' : ℕ × ℕ) :
    ¬ SameColorAdj (bd a T m P) q q' := by
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := near h hS hj
  have U := unitC h hj hc
  have hcol : colorAt (bd a T m P) q = some 1 := col_of_lab hq
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okL a T m) hj (h.cd j) (.inr rfl) hq
    rw [r2L, ite_eq_left hc] at b2
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b1
    rcases Nat.lt_or_ge i (margin a.sum m + 1) with h1 | h1
    · rw [U.l1 i h1] at hcol; simp at hcol
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [← Nat.add_assoc] at hcol ⊢
    rcases Nat.lt_or_ge k (2 * margin a.sum m + 1) with h2 | h2
    · rw [U.l2 k h2] at hcol
      have hk : k % 2 = 0 := by by_contra hk; rw [ite_eq_right hk] at hcol; simp at hcol
      exact U.isol_left (by omega) (by omega) h2 hk q'
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h2
      have := U.l3 k' (by omega)
      rw [show (spL a T m).r1 P j + (3 * margin a.sum m + 2) + k' = (spL a T m).r1 P j +
        (margin a.sum m + 1) + (2 * margin a.sum m + 1 + k') by omega, hcol] at this
      simp at this
  · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okR a T m) hj (h.cd j) (.inr rfl) hq
    rw [r2R, ite_eq_left hc] at b2
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b1
    rcases Nat.lt_or_ge i (4 * margin a.sum m + 2) with h1 | h1
    · rw [zero_add, U.r1 i h1] at hcol; simp at hcol
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [← Nat.add_assoc] at hcol ⊢
    rcases Nat.lt_or_ge k (2 * margin a.sum m + 2 * m + 5) with h2 | h2
    · rw [zero_add, U.r2 k h2] at hcol
      have hk : k % 2 = 0 := by by_contra hk; rw [ite_eq_right hk] at hcol; simp at hcol
      exact U.isol_right (by omega) (by omega) h2 hk (fun _ => rfl) q'
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h2
      have := U.r3 k' (by omega)
      rw [show (spR a T m).r1 P j + (6 * margin a.sum m + 2 * m + 7) + k' = (spR a T m).r1 P j +
        (4 * margin a.sum m + 2) + (2 * margin a.sum m + 2 * m + 5 + k') by omega] at this
      rw [zero_add, this] at hcol
      simp at hcol
  · simp [lab] at hq

/- Two runs of one piece with a common row, one in each column. -/
theorem whole_two {x : Pc} {u k v l : ℕ}
    (h1 : ∀ i < k, (((spL a T m).up m).filter P)[u + i]? = some x)
    (h2 : ∀ i < l, (((spR a T m).up m).filter P)[v + i]? = some x) (o1 : u < v + l) (o2 : v < u + k)
    (g1 : ∀ r, (((spL a T m).up m).filter P)[r]? = some x → u ≤ r ∧ r < u + k)
    (g2 : ∀ r, (((spR a T m).up m).filter P)[r]? = some x → v ≤ r ∧ r < v + l) {q q' : ℕ × ℕ}
    (hq : lab a T m P q = some x) (hq' : lab a T m P q' = some x) : InGroup (bd a T m P) q q' := by
  have c1 : ∀ i < k, colorAt (bd a T m P) (0, u + i) = some x.col := fun i hi =>
    col_of_lab (q := (0, _)) (h1 i hi)
  have c2 : ∀ i < l, colorAt (bd a T m P) (1, v + i) = some x.col := fun i hi =>
    col_of_lab (q := (1, _)) (h2 i hi)
  obtain ⟨c, r⟩ := q
  obtain ⟨c', r'⟩ := q'
  rcases c with _ | _ | c
  · rcases c' with _ | _ | c'
    · exact conn_run' c1 (g1 r hq).1 (g1 r hq).2 (g1 r' hq').1 (g1 r' hq').2
    · exact conn_two c1 c2 o1 o2 (g1 r hq).1 (g1 r hq).2 (g2 r' hq').1 (g2 r' hq').2
    · simp [lab] at hq'
  · rcases c' with _ | _ | c'
    · exact inGroup_symm (conn_two c1 c2 o1 o2 (g1 r' hq').1 (g1 r' hq').2 (g2 r hq).1 (g2 r hq).2)
    · exact conn_run' c2 (g2 r hq).1 (g2 r hq).2 (g2 r' hq').1 (g2 r' hq').2
    · simp [lab] at hq'
  · simp [lab] at hq

/- Once the whites of a gadget are gone, its alternating reds lie in one group. -/
theorem whole_d (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m) (hc : P (.c j) = false)
    {q q' : ℕ × ℕ} (hq : lab a T m P q = some (.d j)) (hq' : lab a T m P q' = some (.d j)) :
    InGroup (bd a T m P) q q' := by
  have hd := present_of_lab hq
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := near h hS hj
  refine whole_two (u := (spL a T m).r1 P j) (k := margin a.sum m + 1) (v := (spR a T m).r1 P j)
    (l := margin a.sum m + m + 3) (fun i hi => Spec.row_d hj (h.cd j) hc hd hi)
    (fun i hi => Spec.row_d hj (h.cd j) hc hd (by simp only [spR]; omega)) (by omega) (by omega)
    (fun r hr => ?_) (fun r hr => ?_) hq hq'
  · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okL a T m) hj (h.cd j) (.inr rfl) hr
    rw [r2L, ite_eq_right (by simp [hc]), ite_eq_left hd] at b2
    exact ⟨b1, by omega⟩
  · obtain ⟨b1, b2⟩ := Spec.loc_mid' (okR a T m) hj (h.cd j) (.inr rfl) hr
    rw [r2R, ite_eq_right (by simp [hc]), ite_eq_left hd] at b2
    exact ⟨b1, by omega⟩

theorem k4L (a : List ℕ) (T m j : ℕ) : margin a.sum m + 1 ≤ (spL a T m).k4 j := by
  simp only [spL]; omega

theorem k4R (a : List ℕ) (T m j : ℕ) : margin a.sum m + 1 ≤ (spR a T m).k4 j := by
  simp only [spR]; omega

/- A separator is one group. -/
theorem whole_s (h : Val a T m P hL hR) (hS : a.sum = m * T) (hj : j < m)
    {q q' : ℕ × ℕ} (hq : lab a T m P q = some (.s j)) (hq' : lab a T m P q' = some (.s j)) :
    InGroup (bd a T m P) q q' := by
  have hs := present_of_lab hq
  obtain ⟨-, -, -, n1, n2⟩ := near h hS hj
  have e1 := k4L a T m j
  have e2 := k4R a T m j
  exact whole_two (u := (spL a T m).r3 P j) (v := (spR a T m).r3 P j)
    (fun i hi => Spec.row_s hj (h.cd j) hs hi)
    (fun i hi => Spec.row_s hj (h.cd j) hs hi) (by omega) (by omega)
    (fun r hr => Spec.loc_s (okL a T m) hj (h.cd j) hr)
    (fun r hr => Spec.loc_s (okR a T m) hj (h.cd j) hr) hq hq'

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
