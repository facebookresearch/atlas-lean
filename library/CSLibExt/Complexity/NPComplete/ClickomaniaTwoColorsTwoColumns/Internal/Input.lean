/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Whole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The base and the input region

Rows of the base tiles, of the white input unit, of the balancer and of the stacks; together with
`Internal.Whole` they give `whole`: a click removes whole pieces.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

/- The kept gadgets. -/
def gads (C : Spec) (P : Pc → Bool) (m : ℕ) : List Pc := ((List.range m).flatMap C.gad).filter P

theorem idx_gads {C : Spec} (hC : C.Ok) {x : Pc} (hx : x ∈ gads C P m) : 0 < x.idx := by
  obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter hx)
  rw [hC.idx_gad hx]; exact Nat.succ_pos _

theorem colL_eq (h : Val a T m P hL hR) : ((spL a T m).up m).filter P = (List.range hL).map .bl ++
    ((if P .z then inL a m else runF P .b (4 * a.sum)) ++ gads (spL a T m) P m) := by
  rw [← List.append_assoc, ← baseL_filter h, Spec.up, List.filter_append]; rfl

theorem colR_eq (h : Val a T m P hL hR) : ((spR a T m).up m).filter P = (List.range hR).map .br ++
    ((runF P .z (8 * a.sum + 1) ++ (List.range a.length).flatMap (stk a P) ++
      runF P .z (4 * T + margin a.sum m + 1)) ++ gads (spR a T m) P m) := by
  rw [← List.append_assoc, ← baseR_filter h, Spec.up, List.filter_append]; rfl

theorem row_bl (h : Val a T m P hL hR) {r : ℕ} (hr : r < hL) :
    lab a T m P (0, r) = some (.bl r) := by
  change (((spL a T m).up m).filter P)[r]? = _
  rw [colL_eq h, List.getElem?_append_left (by simpa using hr)]
  simp [hr]

theorem row_br (h : Val a T m P hL hR) {r : ℕ} (hr : r < hR) :
    lab a T m P (1, r) = some (.br r) := by
  change (((spR a T m).up m).filter P)[r]? = _
  rw [colR_eq h, List.getElem?_append_left (by simpa using hr)]
  simp [hr]

theorem loc_bl (h : Val a T m P hL hR) {q : ℕ × ℕ} {r : ℕ} (hq : lab a T m P q = some (.bl r)) :
    q = (0, r) ∧ r < hL := by
  obtain ⟨c, s⟩ := q
  rcases c with _ | _ | c
  · rcases Nat.lt_or_ge s hL with hs | hs
    · rw [row_bl h hs] at hq
      simp only [Option.some.injEq, Pc.bl.injEq] at hq
      subst hq
      exact ⟨rfl, hs⟩
    · exfalso
      change (((spL a T m).up m).filter P)[s]? = _ at hq
      rw [colL_eq h, List.getElem?_append_right (by simpa using hs)] at hq
      rcases List.mem_append.1 (List.mem_of_getElem? hq) with hm | hm
      · split_ifs at hm
        · simp only [inL, List.mem_append, List.mem_replicate] at hm
          rcases hm with hm | ⟨-, hm⟩
          · rcases mem_altG hm with e | e <;> exact absurd e (by simp)
          · exact absurd hm (by simp)
        · exact absurd (mem_runF hm) (by simp)
      · exact absurd (idx_gads (okL a T m) hm) (by simp [Pc.idx])
  · exfalso
    rcases names_right (List.mem_of_mem_filter (List.mem_of_getElem? (show
      (((spR a T m).up m).filter P)[s]? = _ from hq))) with ⟨_, e⟩ | e | ⟨_, _, e⟩ |
      ⟨_, _, e | e | e | e | e⟩ <;> exact absurd e (by simp)
  · simp [lab] at hq

theorem loc_br (h : Val a T m P hL hR) {q : ℕ × ℕ} {r : ℕ} (hq : lab a T m P q = some (.br r)) :
    q = (1, r) ∧ r < hR := by
  obtain ⟨c, s⟩ := q
  rcases c with _ | _ | c
  · exfalso
    rcases names_left (List.mem_of_mem_filter (List.mem_of_getElem? (show
      (((spL a T m).up m).filter P)[s]? = _ from hq))) with ⟨_, e⟩ | e | e |
      ⟨_, _, e | e | e | e | e⟩ <;> exact absurd e (by simp)
  · rcases Nat.lt_or_ge s hR with hs | hs
    · have := row_br h hs
      rw [show ((0 + 1, s) : ℕ × ℕ) = (1, s) from rfl, this] at hq
      simp only [Option.some.injEq, Pc.br.injEq] at hq
      subst hq
      exact ⟨rfl, hs⟩
    · exfalso
      change (((spR a T m).up m).filter P)[s]? = _ at hq
      rw [colR_eq h, List.getElem?_append_right (by simpa using hs)] at hq
      rcases List.mem_append.1 (List.mem_of_getElem? hq) with hm | hm
      · rw [List.mem_append, List.mem_append, List.mem_flatMap] at hm
        rcases hm with (hm | ⟨i, -, hm⟩) | hm
        · exact absurd (mem_runF hm) (by simp)
        · rcases List.mem_append.1 hm with hm | hm <;> exact absurd (mem_runF hm) (by simp)
        · exact absurd (mem_runF hm) (by simp)
      · exact absurd (idx_gads (okR a T m) hm) (by simp [Pc.idx])
  · simp [lab] at hq

section InputPresent

variable (hz : P .z = true)
include hz

theorem row_in1 (h : Val a T m P hL hR) {i : ℕ} (hi : i < 8 * a.sum) :
    lab a T m P (0, hL + i) = some (if i % 2 = 0 then .z else .b) := by
  change (((spL a T m).up m).filter P)[hL + i]? = _
  have e := get_mid (A := (List.range hL).map Pc.bl) (M := inL a m) (C := gads (spL a T m) P m)
    (i := i)
    (by simp only [inL, List.length_append, altG_length]; omega)
  rw [List.length_map, List.length_range] at e
  rw [colL_eq h, ite_eq_left hz, e, inL, List.getElem?_append_left (by rw [altG_length]; exact hi),
    altG_getElem? hi]

theorem row_in2 (h : Val a T m P hL hR) {i : ℕ}
    (hi : i < 4 * a.sum + a.length + margin a.sum m + 2) :
    lab a T m P (0, hL + (8 * a.sum + i)) = some .z := by
  change (((spL a T m).up m).filter P)[hL + (8 * a.sum + i)]? = _
  have e := get_mid (A := (List.range hL).map Pc.bl) (M := inL a m) (C := gads (spL a T m) P m)
    (i := 8 * a.sum + i)
    (by simp only [inL, List.length_append, altG_length, List.length_replicate]; omega)
  rw [List.length_map, List.length_range] at e
  rw [colL_eq h, ite_eq_left hz, e, inL, List.getElem?_append_right (by rw [altG_length]; omega),
    altG_length, Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left hi]

theorem row_in3 (h : Val a T m P hL hR) {i : ℕ} (hi : i < 8 * a.sum + 1) :
    lab a T m P (1, hR + i) = some .z := by
  change (((spR a T m).up m).filter P)[hR + i]? = _
  have e := get_mid (A := (List.range hR).map Pc.br) (M := runF P .z (8 * a.sum + 1))
    (C := (List.range a.length).flatMap (stk a P) ++ (runF P .z (4 * T + margin a.sum m + 1) ++
      gads (spR a T m) P m)) (i := i) (by rw [length_runF, ite_eq_left hz]; exact hi)
  rw [List.length_map, List.length_range] at e
  rw [colR_eq h, List.append_assoc, List.append_assoc, e, runF, ite_eq_left hz,
    List.getElem?_replicate,
    ite_eq_left hi]

theorem row_in4 (h : Val a T m P hL hR) {i : ℕ} (hi : i < 4 * T + margin a.sum m + 1) :
    lab a T m P (1, hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) + i) = some .z := by
  change (((spR a T m).up m).filter P)[hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) + i]? = _
  have e := get_mid (A := (List.range hR).map Pc.br ++ runF P .z (8 * a.sum + 1) ++
      (List.range a.length).flatMap (stk a P)) (M := runF P .z (4 * T + margin a.sum m + 1))
    (C := gads (spR a T m) P m) (i := i) (by rw [length_runF, ite_eq_left hz]; exact hi)
  rw [List.length_append, List.length_append, List.length_map, List.length_range, length_runF,
    ite_eq_left hz, length_stks, ite_eq_left hz] at e
  rw [colR_eq h]
  simp only [List.append_assoc] at e ⊢
  rw [e, runF, ite_eq_left hz, List.getElem?_replicate, ite_eq_left hi]

theorem loc_zL (h : Val a T m P hL hR) {r : ℕ} {x : Pc} (hx : x = .z ∨ x = .b)
    (hr : lab a T m P (0, r) = some x) :
    hL ≤ r ∧ r < hL + (12 * a.sum + a.length + margin a.sum m + 2) := by
  change (((spL a T m).up m).filter P)[r]? = _ at hr
  rw [colL_eq h, ite_eq_left hz] at hr
  have := loc_mid (fun hm => by
    obtain ⟨r, -, e⟩ := List.mem_map.1 hm
    rcases hx with rfl | rfl <;> exact absurd e (by simp)) (fun hm => by
    have := idx_gads (okL a T m) hm
    rcases hx with rfl | rfl <;> simp [Pc.idx] at this) hr
  simp only [inL, List.length_map, List.length_range, List.length_append, altG_length,
    List.length_replicate] at this
  omega

theorem loc_zR (h : Val a T m P hL hR) {r : ℕ} (hr : lab a T m P (1, r) = some .z) :
    hR ≤ r ∧
      r < hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) + (4 * T + margin a.sum m + 1) := by
  change (((spR a T m).up m).filter P)[r]? = _ at hr
  rw [colR_eq h] at hr
  have := loc_mid (fun hm => by
    obtain ⟨r, -, e⟩ := List.mem_map.1 hm
    exact absurd e (by simp)) (fun hm => by
    have := idx_gads (okR a T m) hm
    simp [Pc.idx] at this) hr
  rw [List.length_append, List.length_append, length_runF, length_runF, length_stks, ite_eq_left hz,
    ite_eq_left hz, ite_eq_left hz, List.length_map, List.length_range] at this
  omega

/- The white input unit is one group. -/
theorem whole_z (h : Val a T m P hL hR) {q q' : ℕ × ℕ}
    (hq : lab a T m P q = some .z) (hq' : lab a T m P q' = some .z) :
    InGroup (bd a T m P) q q' := by
  obtain ⟨-, e1, e2⟩ := h.z hz
  have hRst := Rst_le a P
  have c2 : ∀ i < 4 * a.sum + a.length + margin a.sum m + 2,
      colorAt (bd a T m P) (0, hL + 8 * a.sum + i) = some 0 := fun i hi => by
    rw [Nat.add_assoc]; exact col_of_lab (row_in2 hz h hi)
  have c3 : ∀ i < 8 * a.sum + 1, colorAt (bd a T m P) (1, hR + i) = some 0 := fun i hi =>
    col_of_lab (row_in3 hz h hi)
  have c4 : ∀ i < 4 * T + margin a.sum m + 1,
      colorAt (bd a T m P) (1, hR + (8 * a.sum + 1) + (4 * Rst a P + a.length) + i) = some 0 :=
    fun i hi => col_of_lab (row_in4 hz h hi)
  have key : ∀ q, lab a T m P q = some .z →
      InGroup (bd a T m P) q (0, hL + 8 * a.sum) := fun q hq => by
    have hcol : colorAt (bd a T m P) q = some 0 := col_of_lab hq
    obtain ⟨c, r⟩ := q
    rcases c with _ | _ | c
    · obtain ⟨b1, b2⟩ := loc_zL hz h (.inl rfl) hq
      rcases Nat.lt_or_ge r (hL + 8 * a.sum) with hr | hr
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show hR ≤ r by omega)
        refine inGroup_trans (inGroup_right (c := 0) hcol ?_)
          (inGroup_symm (conn_two c2 c3 (by omega)
          (by omega) le_rfl (by omega) (r' := r) (by omega) (by omega)))
        rw [hk]; exact c3 k (by omega)
      · exact conn_run' c2 hr (by omega) le_rfl (by omega)
    · obtain ⟨b1, b2⟩ := loc_zR hz h hq
      rcases Nat.lt_or_ge r (hR + (8 * a.sum + 1)) with hr | hr
      · exact inGroup_symm (conn_two c2 c3 (by omega) (by omega) le_rfl (by omega) b1 hr)
      rcases Nat.lt_or_ge r (hR + (8 * a.sum + 1) + (4 * Rst a P + a.length)) with hr' | hr'
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show hL + 8 * a.sum ≤ r by omega)
        have e : colorAt (bd a T m P) (0, r) = some 0 := by rw [hk]; exact c2 k (by omega)
        exact inGroup_trans (inGroup_symm (inGroup_right (c := 0) e hcol))
          (conn_run' c2 (by omega) (by omega) le_rfl (by omega))
      · exact inGroup_symm (conn_two c2 c4 (by omega) (by omega) le_rfl (by omega) hr' (by omega))
    · simp [lab] at hq
  exact inGroup_trans (key q hq) (inGroup_symm (key q' hq'))

/- The balancer reds touch no red tile while the white input unit is there. -/
theorem isol_b (h : Val a T m P hL hR) {q : ℕ × ℕ} (hq : lab a T m P q = some .b) (q' : ℕ × ℕ) :
    ¬ SameColorAdj (bd a T m P) q q' := by
  obtain ⟨-, e1, e2⟩ := h.z hz
  have hcol : colorAt (bd a T m P) q = some 1 := col_of_lab hq
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · obtain ⟨b1, b2⟩ := loc_zL hz h (.inr rfl) hq
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b1
    have hi : i < 8 * a.sum := by
      by_contra hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      rw [row_in2 hz h (by omega)] at hq
      simp at hq
    have hp : i % 2 = 1 := by
      rw [row_in1 hz h hi] at hq
      by_contra hp
      rw [ite_eq_left (by omega)] at hq
      simp at hq
    rintro ⟨-, he, hadj⟩
    rw [hcol] at he
    obtain ⟨c, s⟩ := q'
    simp only at hadj
    rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
    · rcases Nat.lt_or_ge (i + 1) (8 * a.sum) with h' | h'
      · have := col_of_lab (row_in1 hz h h')
        rw [ite_eq_left (by omega), show hL + (i + 1) = s by omega, ← he] at this
        simp [Pc.col] at this
      · have := col_of_lab (row_in2 hz h (i := 0) (by omega))
        rw [show hL + (8 * a.sum + 0) = s by omega, ← he] at this
        simp [Pc.col] at this
    · have := col_of_lab (row_in1 hz h (i := i - 1) (by omega))
      rw [ite_eq_left (by omega), show hL + (i - 1) = s by omega, ← he] at this
      simp [Pc.col] at this
    · obtain rfl : c = 1 := by omega
      have := col_of_lab (row_in3 hz h (i := i) (by omega))
      rw [show hR + i = hL + i by omega, ← he] at this
      simp [Pc.col] at this
    · omega
  · exfalso
    rcases names_right (List.mem_of_mem_filter (List.mem_of_getElem? (show
      (((spR a T m).up m).filter P)[r]? = _ from hq))) with ⟨_, e⟩ | e | ⟨_, _, e⟩ |
      ⟨_, _, e | e | e | e | e⟩ <;> exact absurd e (by simp)
  · simp [lab] at hq

end InputPresent

theorem left_of_lab {q : ℕ × ℕ} {x : Pc} (hq : lab a T m P q = some x)
    (hx : ∀ y ∈ (spR a T m).up m, y ≠ x) : ∃ r, q = (0, r) := by
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · exact ⟨r, rfl⟩
  · exact absurd rfl (hx x (List.mem_of_mem_filter (List.mem_of_getElem? (show
      (((spR a T m).up m).filter P)[r]? = _ from hq))))
  · simp [lab] at hq

theorem right_of_lab {q : ℕ × ℕ} {x : Pc} (hq : lab a T m P q = some x)
    (hx : ∀ y ∈ (spL a T m).up m, y ≠ x) : ∃ r, q = (1, r) := by
  obtain ⟨c, r⟩ := q
  rcases c with _ | _ | c
  · exact absurd rfl (hx x (List.mem_of_mem_filter (List.mem_of_getElem? (show
      (((spL a T m).up m).filter P)[r]? = _ from hq))))
  · exact ⟨r, rfl⟩
  · simp [lab] at hq

/- The balancer reds once the white input unit is gone. -/
theorem row_b (h : Val a T m P hL hR) (hz : P .z = false) (hb : P .b = true) {i : ℕ}
    (hi : i < 4 * a.sum) : lab a T m P (0, hL + i) = some .b := by
  change (((spL a T m).up m).filter P)[hL + i]? = _
  have e := get_mid (A := (List.range hL).map Pc.bl) (M := runF P .b (4 * a.sum))
    (C := gads (spL a T m) P m) (i := i) (by rw [length_runF, ite_eq_left hb]; exact hi)
  rw [List.length_map, List.length_range] at e
  rw [colL_eq h, ite_eq_right (by simp [hz]), e, runF, ite_eq_left hb, List.getElem?_replicate,
    ite_eq_left hi]

theorem loc_b (h : Val a T m P hL hR) (hz : P .z = false) {q : ℕ × ℕ}
    (hq : lab a T m P q = some .b) : ∃ r, q = (0, r) ∧ hL ≤ r ∧ r < hL + 4 * a.sum := by
  obtain ⟨r, rfl⟩ := left_of_lab hq fun y hy => by
    rcases names_right hy with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
  refine ⟨r, rfl, ?_⟩
  change (((spL a T m).up m).filter P)[r]? = _ at hq
  rw [colL_eq h, ite_eq_right (by simp [hz])] at hq
  have := loc_mid (fun hm => by
    obtain ⟨r, -, e⟩ := List.mem_map.1 hm
    exact absurd e (by simp)) (fun hm => by
    have := idx_gads (okL a T m) hm
    simp [Pc.idx] at this) hq
  rw [length_runF, List.length_map, List.length_range] at this
  split_ifs at this <;> omega

/- A stack is a run of the right column. -/
theorem split_st (h : Val a T m P hL hR) {i : ℕ} (hi : i < a.length) :
    ∃ u, (∀ k < 4 * a.getD i 0, P (.st i) = true → lab a T m P (1, u + k) = some (.st i)) ∧
      ∀ r, lab a T m P (1, r) = some (.st i) → u ≤ r ∧ r < u + 4 * a.getD i 0 := by
  obtain ⟨d, hd⟩ : ∃ d, a.length = i + 1 + d := ⟨a.length - i - 1, by omega⟩
  have e0 : (List.range a.length).flatMap (stk a P) = (List.range i).flatMap (stk a P) ++
      (runF P (.st i) (4 * a.getD i 0) ++ (runF P .z 1 ++
        ((List.range d).map (i + 1 + ·)).flatMap (stk a P))) := by
    rw [hd, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, stk]
    simp only [List.append_assoc]
  have e : ((spR a T m).up m).filter P = ((List.range hR).map .br ++ (runF P .z (8 * a.sum + 1) ++
      (List.range i).flatMap (stk a P))) ++ (runF P (.st i) (4 * a.getD i 0) ++ (runF P .z 1 ++
        (((List.range d).map (i + 1 + ·)).flatMap (stk a P) ++
          (runF P .z (4 * T + margin a.sum m + 1)
          ++ gads (spR a T m) P m)))) := by
    rw [colR_eq h, e0]; simp only [List.append_assoc]
  refine ⟨((List.range hR).map Pc.br ++ (runF P .z (8 * a.sum + 1) ++
      (List.range i).flatMap (stk a P))).length, fun k hk hs => ?_, fun r hr => ?_⟩
  · change (((spR a T m).up m).filter P)[_]? = _
    rw [e, get_mid (by rw [length_runF, ite_eq_left hs]; exact hk), runF, ite_eq_left hs,
      List.getElem?_replicate, ite_eq_left hk]
  · change (((spR a T m).up m).filter P)[r]? = _ at hr
    rw [e] at hr
    have hstk : ∀ l : List ℕ, i ∉ l → Pc.st i ∉ l.flatMap (stk a P) := fun l hl hm => by
      obtain ⟨k, hk, hm⟩ := List.mem_flatMap.1 hm
      rcases List.mem_append.1 hm with hm | hm
      · have := mem_runF hm
        simp only [Pc.st.injEq] at this
        exact hl (this ▸ hk)
      · exact absurd (mem_runF hm) (by simp)
    have := loc_mid (fun hm => by
      rw [List.mem_append, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · obtain ⟨r, -, e⟩ := List.mem_map.1 hm
        exact absurd e (by simp)
      · exact absurd (mem_runF hm) (by simp)
      · exact hstk _ (by simp) hm) (fun hm => by
      rw [List.mem_append, List.mem_append, List.mem_append] at hm
      rcases hm with hm | hm | hm | hm
      · exact absurd (mem_runF hm) (by simp)
      · refine hstk _ (fun hm => ?_) hm
        obtain ⟨k, -, e⟩ := List.mem_map.1 hm
        omega
      · exact absurd (mem_runF hm) (by simp)
      · have := idx_gads (okR a T m) hm
        simp [Pc.idx] at this) hr
    rw [length_runF] at this
    split_ifs at this <;> omega

theorem st_right {q : ℕ × ℕ} {i : ℕ} (hq : lab a T m P q = some (.st i)) :
    ∃ r, q = (1, r) ∧ i < a.length := by
  obtain ⟨r, rfl⟩ := right_of_lab hq fun y hy => by
    rcases names_left hy with ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
  refine ⟨r, rfl, ?_⟩
  rcases names_right (List.mem_of_mem_filter (List.mem_of_getElem? (show
    (((spR a T m).up m).filter P)[r]? = _ from hq))) with ⟨_, e⟩ | e | ⟨i', hi', e⟩ |
    ⟨_, _, e | e | e | e | e⟩
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · simp only [Pc.st.injEq] at e; exact e ▸ hi'
  all_goals exact absurd e (by simp)

theorem whole_st (h : Val a T m P hL hR) {i : ℕ} {q q' : ℕ × ℕ}
    (hq : lab a T m P q = some (.st i)) (hq' : lab a T m P q' = some (.st i)) :
    InGroup (bd a T m P) q q' := by
  have hs := present_of_lab hq
  obtain ⟨r, rfl, hi⟩ := st_right hq
  obtain ⟨r', rfl, -⟩ := st_right hq'
  obtain ⟨u, h1, h2⟩ := split_st h hi
  exact conn_run' (fun k hk => col_of_lab (h1 k hk hs)) (h2 r hq).1 (h2 r hq).2 (h2 r' hq').1
    (h2 r' hq').2

/- Once the white input unit is gone, all stacks left lie in one group. -/
theorem stacks_together (h : Val a T m P hL hR) (hz : P .z = false) {i i' : ℕ} {q q' : ℕ × ℕ}
    (hq : lab a T m P q = some (.st i)) (hq' : lab a T m P q' = some (.st i')) :
    InGroup (bd a T m P) q q' := by
  have hnil : ∀ k, runF P .z k = [] := fun k => by simp [runF, hz]
  have e : ((spR a T m).up m).filter P = (List.range hR).map .br ++
      ((List.range a.length).flatMap (stk a P) ++ gads (spR a T m) P m) := by
    rw [colR_eq h, hnil, hnil]; simp
  have key : ∀ q i, lab a T m P q = some (.st i) → ∃ r, q = (1, r) ∧ hR ≤ r ∧
      r < hR + ((List.range a.length).flatMap (stk a P)).length := fun q i hq => by
    obtain ⟨r, rfl, hi⟩ := st_right hq
    refine ⟨r, rfl, ?_⟩
    change (((spR a T m).up m).filter P)[r]? = _ at hq
    rw [e] at hq
    have := loc_mid (fun hm => by
      obtain ⟨r, -, e⟩ := List.mem_map.1 hm
      exact absurd e (by simp)) (fun hm => by
      have := idx_gads (okR a T m) hm
      simp [Pc.idx] at this) hq
    rwa [List.length_map, List.length_range] at this
  obtain ⟨r, rfl, a1, a2⟩ := key q i hq
  obtain ⟨r', rfl, b1, b2⟩ := key q' i' hq'
  refine conn_run' (x := 1) (fun k hk => ?_) a1 a2 b1 b2
  have e1 := get_mid (A := (List.range hR).map Pc.br) (M := (List.range a.length).flatMap (stk a P))
    (C := gads (spR a T m) P m) hk
  rw [List.length_map, List.length_range, ← e] at e1
  have hx := List.getElem?_eq_getElem hk
  rw [hx] at e1
  have hm := List.getElem_mem hk
  obtain ⟨i0, -, hm⟩ := List.mem_flatMap.1 hm
  have e2 : ((List.range a.length).flatMap (stk a P))[k] = .st i0 := by
    rcases List.mem_append.1 hm with hm | hm
    · exact mem_runF hm
    · rw [hnil] at hm; simp at hm
  rw [e2] at e1
  exact col_of_lab (q := (1, hR + k)) e1

/- **A click removes whole pieces.** -/
theorem whole (h : Val a T m P hL hR) (hS : a.sum = m * T) {p : ℕ × ℕ}
    (hp : ∃ q, q ≠ p ∧ InGroup (bd a T m P) p q) {q q' : ℕ × ℕ} {x : Pc}
    (hq : lab a T m P q = some x) (hq' : lab a T m P q' = some x)
    (hg : InGroup (bd a T m P) p q) : InGroup (bd a T m P) p q' := by
  -- the gadget pieces have an index below `m`
  have hidx : ∀ j, x.idx = j + 1 → j < m := fun j hj => by
    have : x ∈ (spL a T m).up m ∨ x ∈ (spR a T m).up m := by
      obtain ⟨c, r⟩ := q
      rcases c with _ | _ | c
      · exact .inl (List.mem_of_mem_filter (List.mem_of_getElem? hq))
      · exact .inr (List.mem_of_mem_filter (List.mem_of_getElem? hq))
      · simp [lab] at hq
    rcases this with hx | hx
    · have := (okL a T m).idx_up hx; omega
    · have := (okR a T m).idx_up hx; omega
  cases x with
  | bl r => rw [(loc_bl h hq').1, ← (loc_bl h hq).1]; exact hg
  | br r => rw [(loc_br h hq').1, ← (loc_br h hq).1]; exact hg
  | z => exact inGroup_trans hg (whole_z (present_of_lab hq) h hq hq')
  | b =>
    cases hz : P .z with
    | true => exact absurd hg (not_inGroup_of_isolated (isol_b hz h hq) hp)
    | false =>
      obtain ⟨r, rfl, r1, r2⟩ := loc_b h hz hq
      obtain ⟨r', rfl, r1', r2'⟩ := loc_b h hz hq'
      exact inGroup_trans hg (conn_run' (fun k hk => col_of_lab
        (row_b h hz (present_of_lab hq) hk)) r1 r2 r1' r2')
  | st i => exact inGroup_trans hg (whole_st h hq hq')
  | c j => exact inGroup_trans hg (whole_c h hS (hidx j rfl) hq hq')
  | d j =>
    cases hc : P (.c j) with
    | true => exact absurd hg (not_inGroup_of_isolated (isol_d h hS (hidx j rfl) hc hq) hp)
    | false => exact inGroup_trans hg (whole_d h hS (hidx j rfl) hc hq hq')
  | s j => exact inGroup_trans hg (whole_s h hS (hidx j rfl) hq hq')
  | gl j =>
    have hj := hidx j rfl
    have hn : ∀ y ∈ (spR a T m).up m, y ≠ Pc.gl j := fun y hy => by
      rcases names_right hy with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
    obtain ⟨r, rfl⟩ := left_of_lab hq hn
    obtain ⟨r', rfl⟩ := left_of_lab hq' hn
    have l1 := Spec.loc_G (okL a T m) hj (h.cd j) hq
    have l2 := Spec.loc_G (okL a T m) hj (h.cd j) hq'
    exact inGroup_trans hg (conn_run' (fun k hk => col_of_lab (q := (0, _))
      (Spec.row_G hj (h.cd j) (present_of_lab hq) hk)) l1.1 l1.2 l2.1 l2.2)
  | gr j =>
    have hj := hidx j rfl
    have hn : ∀ y ∈ (spL a T m).up m, y ≠ Pc.gr j := fun y hy => by
      rcases names_left hy with ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
    obtain ⟨r, rfl⟩ := right_of_lab hq hn
    obtain ⟨r', rfl⟩ := right_of_lab hq' hn
    have l1 := Spec.loc_G (okR a T m) hj (h.cd j) hq
    have l2 := Spec.loc_G (okR a T m) hj (h.cd j) hq'
    exact inGroup_trans hg (conn_run' (fun k hk => col_of_lab (q := (1, _))
      (Spec.row_G hj (h.cd j) (present_of_lab hq) hk)) l1.1 l1.2 l2.1 l2.2)
  | ul j =>
    have hj := hidx j rfl
    have hn : ∀ y ∈ (spR a T m).up m, y ≠ Pc.ul j := fun y hy => by
      rcases names_right hy with ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
    obtain ⟨r, rfl⟩ := left_of_lab hq hn
    obtain ⟨r', rfl⟩ := left_of_lab hq' hn
    rw [Spec.loc_U (okL a T m) hj (h.cd j) hq', ← Spec.loc_U (okL a T m) hj (h.cd j) hq]
    exact hg
  | ur j =>
    have hj := hidx j rfl
    have hn : ∀ y ∈ (spL a T m).up m, y ≠ Pc.ur j := fun y hy => by
      rcases names_left hy with ⟨_, rfl⟩ | rfl | rfl | ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> simp
    obtain ⟨r, rfl⟩ := right_of_lab hq hn
    obtain ⟨r', rfl⟩ := right_of_lab hq' hn
    rw [Spec.loc_U (okR a T m) hj (h.cd j) hq', ← Spec.loc_U (okR a T m) hj (h.cd j) hq]
    exact hg

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
