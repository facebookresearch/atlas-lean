/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Schedule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arrival times and the budget of the latency instance
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m : ℕ} {v t g : Token n m → ℕ} {w : Fin n → ℕ} {P C s b : ℕ}

/-- The depth of a job times its mass. -/
def leg (v : Token n m → ℕ) (x : Token n m) := ratio x * v x

/-- The leg of `y` plus twice the legs of all jobs visited earlier in the order `t`. -/
def ideal (v t : Token n m → ℕ) (y : Token n m) :=
  leg v y + 2 * ∑ x, if t x < t y then leg v x else 0

/-- The sum, over ordered pairs of jobs, of the product of masses times the smaller depth. -/
def base (v : Token n m → ℕ) := ∑ x, ∑ y, v x * v y * min (ratio x) (ratio y)

private theorem cost_identity (v : Token n m → ℕ) (ht : Function.Injective t) :
    ∑ y, v y * ideal v t y = base v + 2 * ∑ p, inv v t p := by
  classical
  let A (x y : Token n m) := if t x < t y then v y * leg v x else 0
  let B (x y : Token n m) := v x * v y * min (ratio x) (ratio y)
  let D (x y : Token n m) := inv v t (x,y)
  have h (x y : Token n m) :
      A x y + A y x + (if x = y then v x * leg v x else 0) =
        B x y + (D x y + D y x) := by
    simp only [A, B, D, inv, leg]
    rcases lt_trichotomy (t x) (t y) with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right (mt (congrArg t) h.ne),
        ite_eq_left h, ite_eq_right h.not_gt, add_zero, add_zero, add_zero,
        ← Nat.mul_add, show min (ratio x) (ratio y) + (ratio x - ratio y) = ratio x by omega]
      ring
    · obtain rfl := ht h
      simp
      ring
    · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right (mt (congrArg t) h.ne'),
        ite_eq_right h.not_gt, ite_eq_left h, zero_add, add_zero, zero_add,
        Nat.mul_comm (v y) (v x), ← Nat.mul_add,
        show min (ratio x) (ratio y) + (ratio y - ratio x) = ratio y by omega]
      ring
  have H := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => h i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at H
  rw [sum_comm (f := fun i j => A j i), sum_comm (f := fun i j => D j i)] at H
  have aux (y : Token n m) : v y * ideal v t y = v y * leg v y + 2 * ∑ x, A x y := by
    rw [ideal, mul_add, mul_left_comm (v y) 2, mul_sum]
    simp only [A, mul_ite, mul_zero]
  rw [sum_congr rfl (fun i _ => aux i), sum_add_distrib, ← mul_sum,
    sum_comm (f := fun i j => A j i), Fintype.sum_prod_type]
  change _ = (∑ x, ∑ y, B x y) + 2 * ∑ x, ∑ y, D x y
  omega

/-- Whenever `g` puts one job strictly before another, so does `t`. -/
def Refines (t g : Token n m → ℕ) : Prop := ∀ x y, g x < g y → t x < t y

private theorem inv_le (hr : Refines t g) (v : Token n m → ℕ) :
    ∑ p, inv v g p ≤ ∑ p, inv v t p := by
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  simp only [inv]
  by_cases h : g x < g y
  · rw [ite_eq_left h, ite_eq_left (hr x y h)]
  · rw [ite_eq_right h]; exact Nat.zero_le _

private theorem ratio_le (x : Token n m) : ratio x ≤ 4 * m + 2 := by
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · simp only [ratio]; omega
  · have := start_lt d
    simp only [ratio]
    split <;> omega
  · exact le_rfl

private theorem ratio_lt {x : Token n m} (h : x ≠ lastJob) : ratio x < 4 * m + 2 := by
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · simp only [ratio]; omega
  · have := start_lt d
    simp only [ratio]
    split <;> omega
  · exact (h rfl).elim

private theorem refinement (he : Exclusive g) (v : Token n m → ℕ) :
    ∃ t, Function.Injective t ∧ Refines t g ∧ (∑ p, inv v t p) = ∑ p, inv v g p := by
  let T (x : Token n m) := (4 * m + 3) * g x + ratio x
  have hr : Refines T g := by
    intro x y h
    have hh := Nat.mul_le_mul_left (4 * m + 3) (show g x + 1 ≤ g y from h)
    rw [Nat.mul_succ] at hh
    have := ratio_le x
    unfold T
    omega
  have tie (x y) (h : T x ≤ T y) : g x ≤ g y := le_of_not_gt fun h' => (hr _ _ h').not_ge h
  refine ⟨T, ?_, hr, sum_congr rfl ?_⟩
  · intro x y h
    have e := le_antisymm (tie _ _ h.le) (tie _ _ h.ge)
    rcases he x y e with r | ⟨i,j,k,rfl,rfl⟩
    · exact r
    unfold T at h
    rw [e, Nat.add_left_cancel_iff] at h
    simp only [ratio, point] at h
    simp [point, Fin.ext_iff]
    omega
  · rintro ⟨x,y⟩ _
    simp only [inv]
    rcases lt_trichotomy (g x) (g y) with hl | heq | hl
    · rw [ite_eq_left hl, ite_eq_left (hr _ _ hl)]
    · rw [ite_eq_right heq.not_lt]
      split
      · next h =>
          unfold T at h
          rw [heq] at h
          rw [Nat.sub_eq_zero_of_le (by omega : ratio x ≤ ratio y), mul_zero]
      · rfl
    · rw [ite_eq_right hl.not_gt, ite_eq_right (hr _ _ hl).not_gt]

/-- The item weight for jobs on an arm, and zero for all other jobs. -/
def anchor (w : Fin n → ℕ) : Token n m → ℕ
  | .inl (i,_) => w i
  | .inr _ => 0

/-- The sum over the items of the weight times the number of arm visits before `y`. -/
def preceding (g : Token n m → ℕ) (w : Fin n → ℕ) (y : Token n m) :=
  ∑ i, w i * #((visits m fun k => g (point i k)).filter fun r => r < g y)

/-- Twice the weight of the preceding arm visits, plus the anchor of `y`. -/
def overhead (g : Token n m → ℕ) (w : Fin n → ℕ) (y : Token n m) :=
  2 * preceding g w y + anchor w y

/-- The scaled due time of `x` in the order `t` with visit groups `g`: ideal part and overhead. -/
def due (P C : ℕ) (w : Fin n → ℕ) (v t g : Token n m → ℕ) (x : Token n m) :=
  C * (P * ideal v t x + overhead g w x)

private theorem due_cost (P C : ℕ) (w : Fin n → ℕ) (v g : Token n m → ℕ)
    (ht : Function.Injective t) :
    ∑ y, v y * due P C w v t g y =
    C * (P * (base v + 2 * ∑ p, inv v t p) + ∑ y, v y * overhead g w y) := by
  rw [← cost_identity v ht, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold due
  ring

private theorem overhead_le (w : Fin n → ℕ) (g : Token n m → ℕ) (y : Token n m) :
    overhead g w y ≤ 2 * setup w g := by
  let V := fun i => visits m (fun k => g (point i k))
  have hpre : preceding g w y ≤ setup w g :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (card_filter_le _ _)
  rcases y with ⟨i,k⟩ | y
  · have hm : g (.inl (i,k)) ∈ V i := by
      refine mem_image.mpr ⟨k.val, mem_range.mpr k.isLt, ?_⟩
      simp [point, min_eq_left (Nat.le_of_lt_succ k.isLt)]
    have ht : preceding g w (.inl (i,k)) + w i ≤ setup w g := by
      have hh : ∑ j, (if i = j then w j else 0) = w i := by simp
      rw [← hh, preceding, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      split
      · next h =>
        subst j
        rw [← Nat.mul_succ]
        apply Nat.mul_le_mul_left
        exact card_lt_card (ssubset_iff_of_subset (filter_subset _ _)|>.mpr
          ⟨_, hm, by simp⟩)
      · rw [Nat.add_zero]
        exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    rw [overhead, anchor]
    omega
  · rw [overhead, anchor]
    omega

private theorem terminal_pos (m s : ℕ) : 0 < terminalScale m s := by unfold terminalScale; omega

/-- With positive item weights and a positive scale, every job has positive mass. -/
theorem mass_pos (hp : 0 < P) (hw : ∀ i, 0 < w i) (x : Token n m) :
    0 < mass s b P w x := by
  rcases x with ⟨i,k⟩ | ⟨d,u⟩ | ⟨⟩
  · exact hw _
  · cases u <;> simp [mass, price, guardWeight]
    split <;> omega
  · exact Nat.mul_pos hp (terminal_pos _ _)

/-- The latency bound expressed with the job masses and item weights. -/
def budget (m s b P C : ℕ) (w : Fin n → ℕ) :=
  C * P * (base (m := m) (mass s b P w) +
    2 * ((m + 1) * s * terminalScale m s + excess m s b) + 2) -
    C * P * 2 * (m * ∑ i, w i ^ 2) - 1

private theorem full_setup (hl : ∀ x, x ≠ lastJob → g x < g lastJob) :
    overhead g w lastJob = 2 * setup w g := by
  rw [overhead, show anchor w (lastJob (m := m)) = 0 by rfl, add_zero, preceding, setup]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [filter_true_of_mem]
  intro r hr
  obtain ⟨k, -, rfl⟩ := mem_image.mp hr
  exact hl _ (by simp [lastJob, point])

/-- For positive weights and large scales, a grouped order with due times in the budget is cheap. -/
theorem cheap_of_due (hp : (m + 1) * s < P) (hC : 0 < C) (hw : ∀ i, 0 < w i)
    (he : Exclusive g) (ht : Function.Injective t) (hr : Refines t g)
    (hc : ∑ y, mass s b P w y * due P C w (mass s b P w) t g y ≤ budget m s b P C w) :
    Cheap s b P w g := by
  let v := mass (m := m) s b P w
  have hp' : 0 < P := by omega
  have hv : ∀ y, 0 < v y := mass_pos hp' hw
  have hpos : 0 < ∑ y, v y * due P C w v t g y := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun y => v y * due P C w v t g y)
      (fun _ _ => Nat.zero_le _) (mem_univ lastJob))
    exact Nat.mul_pos (hv _) (Nat.mul_pos hC (Nat.add_pos_left (Nat.mul_pos hp'
      (Nat.add_pos_left (Nat.mul_pos (by simp [lastJob, ratio]) (hv _)) _)) _))
  rw [due_cost P C w _ g ht] at hc hpos
  unfold budget at hc
  let A := (m + 1) * s * terminalScale m s + excess m s b
  let D := m * ∑ i, w i ^ 2
  have hraw : P * (2 * (∑ p, inv v t p) + 2 * D) + (∑ y, v y * overhead g w y) <
      P * (2 * A + 2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := C)
    change C * (P * (base v + 2 * ∑ p, inv v t p) + ∑ y, v y * overhead g w y) ≤
      C * P * (base v + 2 * A + 2) - C * P * 2 * D - 1 at hc
    have hbig : C * (P * (base v + 2 * ∑ p, inv v t p) + ∑ y, v y * overhead g w y) +
        C * P * 2 * D < C * P * (base v + 2 * A + 2) := by omega
    nlinarith only [hbig]
  have hsum : ∑ p, inv v t p ≤ A := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left P (Nat.mul_le_mul_left 2 h)
    rw [Nat.mul_succ] at hmul
    rw [Nat.mul_add P] at hraw
    omega
  have hi := (inv_le hr v).trans hsum
  have hl : ∀ x, x ≠ lastJob → g x < g lastJob := by
    intro x hx
    have hn : g x ≠ g lastJob := by
      intro h
      rcases he _ _ h with h' | ⟨i,j,k,_,e⟩
      · exact hx h'
      · simp [point, lastJob] at e
    by_contra! hh
    have hk := (single_le_sum (f := inv v g) (fun _ _ => Nat.zero_le _)
      (mem_univ (lastJob,x))).trans hi
    simp only [inv, ite_eq_left (show g lastJob < g x by omega)] at hk
    have lower : P * terminalScale m s ≤ A :=
      ((Nat.le_mul_of_pos_right (v lastJob) (hv x)).trans
        (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (ratio_lt hx)))).trans hk
    have hh' := Nat.mul_le_mul_right (terminalScale m s) hp
    rw [Nat.succ_mul] at hh'
    have := excess_lt m s b
    unfold A at lower
    omega
  have hlast := single_le_sum (f := fun y => v y * overhead g w y) (fun _ _ => Nat.zero_le _)
    (mem_univ lastJob)
  rw [full_setup hl] at hlast
  change P * terminalScale m s * (2 * setup w g) ≤ _ at hlast
  have hfinal : (∑ p, inv v t p) + terminalScale m s * setup w g + D < A + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * P)
    nlinarith only [hraw, hlast]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (inv_le hr v) _) _).trans
    (Nat.le_of_lt_succ hfinal)

/-- For large scales, a cheap order has an injective refinement with due times within the budget. -/
theorem due_of_cheap {W : ℕ} (he : Exclusive g) (hc : Cheap s b P w g)
    (hP : (∑ y : Token n m, mass s b P w y) = W + P * terminalScale m s)
    (hu : W * ((m + 1) * s) < P)
    (hC : 2 * (∑ y : Token n m, mass s b P w y) ^ 2 < C) :
    ∃ t, Function.Injective t ∧ Refines t g ∧
      ∑ y, mass s b P w y * (due P C w (mass s b P w) t g y +
        2 * ∑ z : Token n m, mass s b P w z) ≤
        budget m s b P C w := by
  let v := mass (m := m) s b P w
  obtain ⟨t,ht,hr,hi⟩ := refinement he v
  refine ⟨t, ht, hr, ?_⟩
  have hs : setup w g ≤ (m + 1) * s := by
    by_contra! h
    have hd := Nat.mul_le_mul_right (terminalScale m s) h
    rw [Nat.succ_mul, Nat.mul_comm (setup w g)] at hd
    have := excess_lt m s b
    unfold Cheap at hc
    omega
  have ho : (∑ y, v y * overhead g w y) ≤ (W + P * terminalScale m s) * (2 * setup w g) := by
    rw [← hP, sum_mul]
    exact sum_le_sum fun y _ => Nat.mul_le_mul_left _ (overhead_le _ _ _)
  have hv := (Nat.mul_le_mul_left W hs).trans_lt hu
  let D := m * ∑ i, w i ^ 2
  let A := (m + 1) * s * terminalScale m s + excess m s b
  change (∑ p, inv v g p) + terminalScale m s * setup w g + D ≤ A at hc
  have hbound : P * (base v + 2 * ∑ p, inv v t p) + (∑ y, v y * overhead g w y) +
      P * 2 * D + 1 ≤ P * (base v + 2 * A + 2) := by
    rw [hi]
    have hh := Nat.mul_le_mul_left (2 * P) hc
    nlinarith only [hh, ho, hv]
  have hmul := Nat.mul_le_mul_left C hbound
  change (∑ y, v y * (due P C w v t g y + 2 * ∑ z, v z)) ≤ _
  simp_rw [mul_add (v _)]
  rw [sum_add_distrib, due_cost P C w v g ht, ← sum_mul]
  unfold budget
  apply Nat.le_sub_of_add_le
  apply Nat.le_sub_of_add_le
  change 2 * (∑ y, v y) ^ 2 < C at hC
  change _ ≤ C * P * (base v + 2 * A + 2)
  unfold D at hmul
  nlinarith only [hmul, hC]

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
