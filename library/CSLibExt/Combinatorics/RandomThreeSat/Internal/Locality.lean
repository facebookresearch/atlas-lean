/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality of a bounded continuation cost
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy

variable {n : ℕ} {x y : Census n} {B A S : ℝ} {L : Toll}

/-- Bounding all the nonconstant coefficients of an affine cost. -/
structure Toll.Bounded (L : Toll) (B : ℝ) : Prop where
  /-- The common bound is at least one. -/
  pos : 1 ≤ B
  /-- Bound for the binary coefficient. -/
  two : |L.two| ≤ B
  /-- Bound for the ternary coefficient. -/
  three : |L.three| ≤ B
  /-- Bound for the positive queue coefficient. -/
  good : |L.good| ≤ B
  /-- Bound for the negative queue coefficient. -/
  bad : |L.bad| ≤ B
  /-- Bound for the unused slot coefficient. -/
  dust : |L.dust| ≤ B
  /-- Bound for the degree test. -/
  test : ∀ i j, |L.test i j| ≤ B

-- Under `Below`, the change in the score of one bounded test is controlled by the free-degree
-- loss.
theorem Below.test_diff (h : x.Below y) {f : TestFn} (hB : 0 ≤ B) (hf : ∀ i j, |f i j| ≤ B) :
    |x.score f - y.score f| ≤ 2*B*(y.volume-x.volume) := by
  unfold volume score
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ => ?_)
  have h₁ := h.tokens v true
  have h₂ := h.tokens v false
  by_cases he : x.d v true = y.d v true ∧ x.d v false = y.d v false
  · simp [he]
  have hh : (1:ℝ) ≤ ((y.d v true:ℝ) + y.d v false) - ((x.d v true:ℝ) + x.d v false) := by
    rw [le_sub_iff_add_le]; exact_mod_cast (by omega : 1 + (x.d v true+x.d v false) ≤
      y.d v true+y.d v false)
  refine le_trans (abs_sub _ _) ?_
  exact (add_le_add (hf _ _) (hf _ _)).trans
    (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) hh)

-- A quiet state has no pending tokens of either sign and no retired positions.
theorem Quiet.zero (h : x.Quiet) : x.q false = 0 ∧ x.q true = 0 ∧ x.trash = 0 := by
  have hw := h.1
  unfold waiting at hw
  exact ⟨by omega,by omega,h.2⟩

-- For `A ≥ 20`, workload covers shift, expenditure, waiting and dust.
theorem load_lower (x y : Census n) (hA : 20 ≤ A) :
    S + y.spent x + x.waiting + x.trash ≤ (y.load S A).eval x := by
  rw [load_eq,waiting,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) (x.q false)),
    Nat.cast_nonneg (α := ℝ) (x.q false),Nat.cast_nonneg (α := ℝ) (x.q true),
    Nat.cast_nonneg (α := ℝ) x.trash]

-- Under `Below` with `A ≥ 20`, workload is at least the shift.
theorem shift_le_load (h : x.Below y) (hA : 20 ≤ A) (S : ℝ) : S ≤ (y.load S A).eval x :=
  (show S ≤ S + y.spent x + x.waiting + x.trash by
    linarith [h.spent_nonneg,Nat.cast_nonneg (α := ℝ) x.waiting,
      Nat.cast_nonneg (α := ℝ) x.trash]).trans
      (load_lower x y hA)

-- The initial workload at a quiet state is exactly the shift.
theorem load_start (h : x.Quiet) (S A : ℝ) : (x.load S A).eval x = S := by
  obtain ⟨h₁,h₂,h₃⟩ := h.zero
  rw [load_eq]; simp [spent,h₁,h₂,h₃]

-- From a quiet reference to a state below it, bound the cost drop by `4*B` times the sum of
-- expenditure, waiting and dust.
theorem Toll.Bounded.lower (hL : L.Bounded B) (hy : y.Quiet) (hx : x.Below y) :
    L.eval y - L.eval x ≤ 4*B*(y.spent x + x.waiting + x.trash) := by
  have hb : 0 ≤ B := zero_le_one.trans hL.pos
  have h₁ := (abs_le.mp (hx.test_diff hb hL.test)).1
  have h₂ : |L.two*((x.a:ℝ)-y.a)| ≤ B * y.spent x := by
    rw [abs_mul]; exact mul_le_mul hL.two hx.spent_bounds.1 (abs_nonneg _) hb
  have h₃ : |L.three*((x.b:ℝ)-y.b)| ≤ B * y.spent x := by
    rw [abs_mul]; exact mul_le_mul hL.three hx.spent_bounds.2.1 (abs_nonneg _) hb
  obtain ⟨h₄,h₅,h₆⟩ := hy.zero
  simp only [Toll.eval,h₄,h₅,h₆,Nat.cast_zero,waiting,Nat.cast_add]
  linarith only [h₁,(abs_le.mp h₂).1,(abs_le.mp h₃).1,
    mul_le_mul_of_nonneg_left hx.spent_bounds.2.2.2 hb,
    mul_le_mul_of_nonneg_right (abs_le.mp hL.good).1 (Nat.cast_nonneg (α := ℝ) (x.q true)),
    mul_le_mul_of_nonneg_right (abs_le.mp hL.bad).1 (Nat.cast_nonneg (α := ℝ) (x.q false)),
    mul_le_mul_of_nonneg_right (abs_le.mp hL.dust).1 (Nat.cast_nonneg (α := ℝ) x.trash),
    show 0 ≤ B*x.q true by positivity,show 0 ≤ B*x.q false by positivity,
    show 0 ≤ B*x.trash by positivity]

-- For coefficients bounded by `B`, the cost increase on restart is at most `B*(1+2*waiting)`.
theorem Toll.Bounded.reset (hL : L.Bounded B) (x : Census n) :
    L.eval x.trigger.restart - L.eval x ≤ B * (1+2*x.waiting) := by
  have hb : 0 ≤ B := zero_le_one.trans hL.pos
  have ha : ((x.a-1:ℕ):ℝ) ≤ x.a := Nat.cast_le.mpr (Nat.sub_le _ _)
  have ha' : (x.a:ℝ) ≤ ((x.a-1:ℕ):ℝ) + 1 := by exact_mod_cast (by omega : x.a ≤ x.a-1+1)
  have hh : |L.two * (((x.a-1:ℕ):ℝ)-x.a)| ≤ B*1 := by
    rw [abs_mul]
    exact mul_le_mul hL.two (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) hb
  have hq : x.trigger.restart.q false ≤ x.waiting := by
    simp only [trigger,restart,waiting,↓reduceIte,Bool.false_eq_true,Nat.sub_zero]; omega
  have hd := mul_le_mul_of_nonneg_right (abs_le.mp hL.bad).2
    (Nat.cast_nonneg (α := ℝ) (x.trigger.restart.q false))
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hq) hb
  have he : L.eval x.trigger.restart - L.eval x =
      L.two*(((x.a-1:ℕ):ℝ)-x.a) + L.bad*x.trigger.restart.q false -
        L.good*x.q true - L.bad*x.q false := by
    simp only [Toll.eval,trigger,restart,score,↓reduceIte,Nat.cast_zero]
    ring
  rw [he]
  have hw : (x.waiting:ℝ) = x.q false + (x.q true:ℝ) := Nat.cast_add _ _
  linarith only [hd,h₁,(abs_le.mp hh).2,congrArg (fun z => B*z) hw,
    mul_le_mul_of_nonneg_right (abs_le.mp hL.good).1 (Nat.cast_nonneg (α := ℝ) (x.q true)),
    mul_le_mul_of_nonneg_right (abs_le.mp hL.bad).1 (Nat.cast_nonneg (α := ℝ) (x.q false))]

-- Under `Below` with `A ≥ 20` and `S ≥ 1`, the restarted workload is at most `A+2` times its old
-- value.
theorem load_reset (hx : x.Below y) (hA : 20 ≤ A) (hS : 1 ≤ S) :
    (y.load S A).eval x.trigger.restart ≤ (A+2)*(y.load S A).eval x := by
  have hw : 1 + (x.waiting:ℝ) ≤ (y.load S A).eval x := by
    linarith [load_lower (S := S) x y hA,hx.spent_nonneg,Nat.cast_nonneg (α := ℝ) x.trash]
  have ha : (x.a:ℝ) ≤ ((x.a-1:ℕ):ℝ) + 1 := by exact_mod_cast (by omega : x.a ≤ x.a-1+1)
  have hq : x.trigger.restart.q false ≤ x.waiting := by
    simp only [trigger,restart,waiting,↓reduceIte,Bool.false_eq_true,Nat.sub_zero]; omega
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hq) (show 0 ≤ A by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ A by linarith)
  have he : (y.load S A).eval x.trigger.restart - (y.load S A).eval x =
      ((x.a:ℝ) - ((x.a-1:ℕ):ℝ)) + A*x.trigger.restart.q false -
        12*x.q true - A*x.q false := by
    simp only [load_eq,spent,volume,score,trigger,restart,↓reduceIte,Nat.cast_zero]
    ring
  have ha₀ : 0 ≤ A := by linarith
  linarith only [hw,ha,h₁,h₂,he,ha₀,
    mul_nonneg ha₀ (Nat.cast_nonneg (α := ℝ) (x.q false)),
    Nat.cast_nonneg (α := ℝ) (x.q true),Nat.cast_nonneg (α := ℝ) x.waiting]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
