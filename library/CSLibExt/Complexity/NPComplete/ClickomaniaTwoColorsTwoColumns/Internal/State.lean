/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Rows
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Geometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# States of the play and the shift between the two columns

`Val P hL hR` lists what holds for the set `P` of the pieces still there at every moment of a
play; the base has `hL` tiles left on the left and `hR` on the right. The number of rows below
gadget `j` in the two columns differs by `4 (T [z] + R - S [b] + T N j)` up to an error of at most
`j (m + 6) + 1`, where `R` is the total of the stacks still present and `N j` counts the
separators present below gadget `j` (`z` apart).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania
open Spec (runF length_runF mem_runF)

/- The total of the stacks present. -/
def Rst (a : List ℕ) (P : Pc → Bool) : ℕ :=
  ((List.range a.length).map fun i => if P (.st i) then a.getD i 0 else 0).sum

/- The number of separators present after the gadgets below `j`. -/
def Nsep (P : Pc → Bool) (j : ℕ) : ℕ := ((List.range j).map fun i => if P (.s i) then 1 else 0).sum

theorem Nsep_succ (P : Pc → Bool) (j : ℕ) :
    Nsep P (j + 1) = Nsep P j + if P (.s j) then 1 else 0 := by
  simp [Nsep, List.range_succ]

theorem Rst_le (a : List ℕ) (P : Pc → Bool) : Rst a P ≤ a.sum := by
  have h : ∀ l : List ℕ, (l.map fun i => if P (.st i) then a.getD i 0 else 0).sum ≤
      (l.map fun i => a.getD i 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> omega
  have := h (List.range a.length)
  rwa [map_getD_range] at this

section

variable {a : List ℕ} {T m : ℕ} {P : Pc → Bool} {hL hR j : ℕ}

theorem okL (a : List ℕ) (T m : ℕ) : (spL a T m).Ok := by
  refine ⟨fun x hx => ?_, fun _ => .inl rfl, fun _ => .inl rfl⟩
  simp only [spL, inL, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with ⟨r, -, rfl⟩ | hx | ⟨-, rfl⟩
  · rfl
  · rcases mem_altG hx with rfl | rfl <;> rfl
  · rfl

theorem okR (a : List ℕ) (T m : ℕ) : (spR a T m).Ok := by
  refine ⟨fun x hx => ?_, fun _ => .inr rfl, fun _ => .inr rfl⟩
  simp only [spR, inR, List.mem_append, List.mem_map, List.mem_replicate, List.mem_flatMap,
    List.mem_singleton] at hx
  rcases hx with ⟨r, -, rfl⟩ | (⟨-, rfl⟩ | ⟨i, -, ⟨-, rfl⟩ | rfl⟩) | ⟨-, rfl⟩ <;> rfl

/- What holds for the set of the pieces still there at every moment of a play. -/
structure Val (a : List ℕ) (T m : ℕ) (P : Pc → Bool) (hL hR : ℕ) : Prop where
  bl : ∀ r < 2 * m, P (.bl r) = decide (r < hL)
  br : ∀ r < 2 * m, P (.br r) = decide (r < hR)
  hL2 : hL ≤ 2 * m
  hR2 : hR ≤ 2 * m
  d1 : hL ≤ hR + 1
  d2 : hR ≤ hL + 1
  cd : ∀ j, P (.c j) = true → P (.d j) = true
  z : P .z = true → P .b = true ∧ hL = 2 * m ∧ hR = 2 * m
  b : P .b = true → hL = 2 * m

theorem filter_range_lt {n h : ℕ} {f : ℕ → Pc} (hf : ∀ r < n, P (f r) = decide (r < h))
    (hh : h ≤ n) :
    ((List.range n).map f).filter P = (List.range h).map f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [List.range_add, List.map_append, List.filter_append, List.filter_eq_self.2 fun x hx => ?_,
    List.filter_eq_nil_iff.2 fun x hx => ?_, List.append_nil]
  · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [hf _ (by omega)]
    simp
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [hf _ (by omega)]
    simpa using hr

/- The part of the left column below the first gadget. -/
theorem baseL_filter (h : Val a T m P hL hR) : (spL a T m).base.filter P =
    (List.range hL).map .bl ++ (if P .z then inL a m else runF P .b (4 * a.sum)) := by
  simp only [spL]
  rw [List.filter_append, filter_range_lt h.bl h.hL2]
  congr 1
  unfold inL
  rw [List.filter_append, List.filter_replicate]
  cases hz : P .z with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    congr 1
    refine List.filter_eq_self.2 fun x hx => ?_
    rcases mem_altG hx with rfl | rfl
    · exact hz
    · exact (h.z hz).1
  | false =>
    rw [ite_eq_right (by simp), ite_eq_right (by simp), List.append_nil]
    unfold runF
    cases hb : P .b with
    | true => rw [ite_eq_left rfl, filter_altG_right hz hb, show 8 * a.sum / 2 = 4 * a.sum by omega]
    | false =>
      rw [ite_eq_right (by simp)]
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      rcases mem_altG hx with rfl | rfl
      · simp [hz]
      · simp [hb]

/- The kept part of the stack section. -/
def stk (a : List ℕ) (P : Pc → Bool) (i : ℕ) : List Pc :=
  runF P (.st i) (4 * a.getD i 0) ++ runF P .z 1

theorem baseR_filter (h : Val a T m P hL hR) : (spR a T m).base.filter P =
    (List.range hR).map .br ++
      (runF P .z (8 * a.sum + 1) ++ (List.range a.length).flatMap (stk a P) ++
      runF P .z (4 * T + margin a.sum m + 1)) := by
  simp only [spR]
  rw [List.filter_append, filter_range_lt h.br h.hR2]
  congr 1
  unfold inR
  rw [List.filter_append, List.filter_append, List.filter_replicate, List.filter_replicate,
    List.filter_flatMap]
  congr 2
  refine List.flatMap_congr fun i _ => ?_
  unfold stk runF
  rw [List.filter_append, List.filter_replicate]
  congr 1
  simp [List.filter_singleton]

theorem length_stks (P : Pc → Bool) : ((List.range a.length).flatMap (stk a P)).length =
    4 * Rst a P + if P .z then a.length else 0 := by
  have h : ∀ l : List ℕ, (l.flatMap (stk a P)).length =
      4 * (l.map fun i => if P (.st i) then a.getD i 0 else 0).sum + if P .z then l.length else 0 :=
    fun l => by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.flatMap_cons, List.length_append, ih, stk, List.length_append, length_runF,
          length_runF]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        split_ifs <;> omega
  rw [h, List.length_range]
  rfl

theorem r0L_zero (h : Val a T m P hL hR) : (spL a T m).r0 P 0 =
    hL + if P .z then 12 * a.sum + a.length + margin a.sum m + 2 else
      if P .b then 4 * a.sum else 0 := by
  have : ((spL a T m).up 0) = (spL a T m).base := by simp [Spec.up]
  rw [Spec.r0, this, baseL_filter h, List.length_append, List.length_map, List.length_range]
  congr 1
  cases hz : P .z
  · simp [length_runF]
  · simp only [inL, ite_eq_left, List.length_append, altG_length, List.length_replicate]
    omega

theorem r0R_zero (h : Val a T m P hL hR) : (spR a T m).r0 P 0 =
    hR + 4 * Rst a P +
      if P .z then 8 * a.sum + 1 + a.length + (4 * T + margin a.sum m + 1) else 0 := by
  have : ((spR a T m).up 0) = (spR a T m).base := by simp [Spec.up]
  rw [Spec.r0, this, baseR_filter h, List.length_append, List.length_map, List.length_range,
    List.length_append, List.length_append, length_runF, length_runF, length_stks]
  split_ifs <;> omega

/- The numbers of rows below the parts of gadget `j`, in each column. -/
theorem r1L (P : Pc → Bool) (j : ℕ) :
    (spL a T m).r1 P j = (spL a T m).r0 P j + if P (.gl j) then m + 5 else 0 :=
  rfl
theorem r1R (P : Pc → Bool) (j : ℕ) :
    (spR a T m).r1 P j = (spR a T m).r0 P j + if P (.gr j) then 3 else 0 :=
  rfl
theorem r2L (P : Pc → Bool) (j : ℕ) : (spL a T m).r2 P j = (spL a T m).r1 P j +
    if P (.c j) then 7 * margin a.sum m + 2 * m + 8 else
      if P (.d j) then margin a.sum m + 1 else 0 := by
  unfold Spec.r2
  congr 1
  split_ifs
  · simp only [spL]; omega
  · rfl
  · rfl
theorem r2R (P : Pc → Bool) (j : ℕ) : (spR a T m).r2 P j = (spR a T m).r1 P j +
    if P (.c j) then 7 * margin a.sum m + 3 * m + 10 else
      if P (.d j) then margin a.sum m + m + 3 else 0 := by
  unfold Spec.r2
  congr 1
  split_ifs
  · simp only [spR]; omega
  · rfl
  · rfl
theorem r3L (P : Pc → Bool) (j : ℕ) :
    (spL a T m).r3 P j = (spL a T m).r2 P j + if P (.ul j) then 1 else 0 :=
  rfl
theorem r3R (P : Pc → Bool) (j : ℕ) :
    (spR a T m).r3 P j = (spR a T m).r2 P j + if P (.ur j) then 1 else 0 :=
  rfl

/- **The shift between the columns below gadget `j`.** -/
theorem shift (h : Val a T m P hL hR) (hj : j < m) : ∃ E : ℤ, |E| ≤ j * (m + 6) ∧
    ((∀ i < j, P (.gl i) = true ∧ P (.gr i) = true ∧ P (.d i) = true ∧ P (.ul i) = true ∧
      P (.ur i) = true) → E = 0) ∧
    ((spR a T m).r0 P j : ℤ) - (spL a T m).r0 P j = (hR : ℤ) - hL +
      4 * ((if P .z then (T : ℤ) else 0) + Rst a P - (if P .b then (a.sum : ℤ) else 0) +
        T * Nsep P j) +
      E := by
  induction j with
  | zero =>
    refine ⟨0, by simp, fun _ => rfl, ?_⟩
    rw [r0L_zero h, r0R_zero h]
    simp only [Nsep, List.range_zero, List.map_nil, List.sum_nil]
    cases hz : P .z
    · cases hb : P .b <;> simp <;> omega
    · rw [(h.z hz).1]
      simp only [↓reduceIte]
      push_cast
      omega
  | succ j ih =>
    obtain ⟨E, hE, hE0, e⟩ := ih (by omega)
    have h1 : (spL a T m).r0 P (j + 1) = _ := Spec.r0_succ (h.cd j)
    have h2 : (spR a T m).r0 P (j + 1) = _ := Spec.r0_succ (h.cd j)
    rw [r3L, r2L, r1L] at h1
    rw [r3R, r2R, r1R] at h2
    have k1 : (spL a T m).k4 j = 4 * ((j + 1) * T) + margin a.sum m + 1 := rfl
    have k2 : (spR a T m).k4 j = 4 * ((j + 2) * T) + margin a.sum m + 1 := by
      simp only [spR, ite_eq_left hj]
    have k3 : (j + 2) * T = (j + 1) * T + T := by ring
    rw [k1] at h1
    rw [k2, k3] at h2
    rw [h1, h2, Nsep_succ]
    have hcd := h.cd j
    refine ⟨E + ((if P (.gr j) then 3 else 0) - (if P (.gl j) then (m : ℤ) + 5 else 0) +
      (if P (.d j) then (m : ℤ) + 2 else 0) + (if P (.ur j) then 1 else 0) -
      (if P (.ul j) then 1 else 0)), ?_, fun hall => ?_, ?_⟩
    · have : |((if P (.gr j) then 3 else 0) - (if P (.gl j) then (m : ℤ) + 5 else 0) +
          (if P (.d j) then (m : ℤ) + 2 else 0) + (if P (.ur j) then 1 else 0) -
          (if P (.ul j) then 1 else 0))| ≤ (m : ℤ) + 6 := by
        rw [abs_le]
        split_ifs <;> constructor <;> omega
      have t := abs_add_le E
        ((if P (.gr j) then 3 else 0) - (if P (.gl j) then (m : ℤ) + 5 else 0) +
          (if P (.d j) then (m : ℤ) + 2 else 0) + (if P (.ur j) then 1 else 0) -
          (if P (.ul j) then 1 else 0))
      push_cast
      linarith
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hall j (Nat.lt_succ_self j)
      rw [hE0 fun i hi => hall i (by omega), g1, g2, g3, g4, g5]
      simp only [↓reduceIte]
      ring
    · have e1 : ((if P (.c j) then 7 * margin a.sum m + 3 * m + 10 else
          if P (.d j) then margin a.sum m + m + 3 else 0 : ℕ) : ℤ) =
          ((if P (.c j) then 7 * margin a.sum m + 2 * m + 8 else
          if P (.d j) then margin a.sum m + 1 else 0 : ℕ) : ℤ) +
            if P (.d j) then (m : ℤ) + 2 else 0 := by
        cases hc : P (.c j) with
        | true => rw [hcd hc]; simp only [↓reduceIte]; omega
        | false => cases P (.d j) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have e2 : ((if P (.s j) then 4 * ((j + 1) * T + T) + margin a.sum m + 1 else 0 : ℕ) : ℤ) =
          ((if P (.s j) then 4 * ((j + 1) * T) + margin a.sum m + 1 else 0 : ℕ) : ℤ) +
            4 * (T * ((if P (.s j) then 1 else 0 : ℕ) : ℤ)) := by
        cases P (.s j) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
      have e3 : ((if P (.gr j) then 3 else 0 : ℕ) : ℤ) = if P (.gr j) then 3 else 0 := by
        split_ifs <;> rfl
      have e4 : ((if P (.gl j) then m + 5 else 0 : ℕ) : ℤ) =
          if P (.gl j) then (m : ℤ) + 5 else 0 := by
        split_ifs <;> simp
      have e5 : ((if P (.ur j) then 1 else 0 : ℕ) : ℤ) = if P (.ur j) then 1 else 0 := by
        split_ifs <;> rfl
      have e6 : ((if P (.ul j) then 1 else 0 : ℕ) : ℤ) = if P (.ul j) then 1 else 0 := by
        split_ifs <;> rfl
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
        Nat.cast_add, Nat.cast_add, Nat.cast_add, e1, e2, e3, e4, e5, e6, mul_add]
      linarith

end

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
