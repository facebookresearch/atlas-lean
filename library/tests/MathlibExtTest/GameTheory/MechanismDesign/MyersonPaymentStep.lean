/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MyersonPaymentStep

import Mathlib.Tactic

open MathlibExt.GameTheory.MechanismDesign

/-- One breakpoint: the allocation is `0` below `3` and `2` from `3` on. The Myerson
payment at bid `5` is `3 * 2 = 6`, and at bid `2` it is `0`. -/
example {Q : ℝ → ℝ} (hQ : ∀ t, 0 ≤ t → Q t = if (3 : ℝ) ≤ t then 2 else 0) :
    myersonPayment Q 5 = 6 ∧ myersonPayment Q 2 = 0 := by
  have hQ' : ∀ t, 0 ≤ t →
      Q t = 0 + ∑ _k : Fin 1, (if (3 : ℝ) ≤ t then 2 else 0) := by
    intro t ht
    rw [hQ t ht]
    norm_num
  constructor
  · rw [myersonPayment_eq_sum_of_step_of_forall 0 (fun _ => 3) (fun _ => 2)
      (fun _ => by norm_num) hQ' (b := 5) (by norm_num)]
    norm_num
  · rw [myersonPayment_eq_sum_of_step_of_forall 0 (fun _ => 3) (fun _ => 2)
      (fun _ => by norm_num) hQ' (b := 2) (by norm_num)]
    norm_num

/-- Repeated and unsorted breakpoints with a negative jump, evaluated at a breakpoint:
with `c = 1`, breakpoints `3, 1, 3` and jumps `-1, 2, 2`, the curve at bid `3` is `4`,
its integral to `3` is `7`, and the payment is `12 - 7 = 5 = 3 * (-1) + 1 * 2 + 3 * 2`. -/
example {Q : ℝ → ℝ}
    (hQ : ∀ t, 0 ≤ t →
      Q t = 1 + ∑ k, if (![(3 : ℝ), 1, 3] k) ≤ t then ![(-1 : ℝ), 2, 2] k else 0) :
    myersonPayment Q 3 = 5 := by
  rw [myersonPayment_eq_sum_of_step_of_forall 1 ![3, 1, 3] ![-1, 2, 2]
    (fun k => by fin_cases k <;> norm_num) hQ (b := 3) (by norm_num)]
  norm_num [Fin.sum_univ_three]

/-- A curve that loses ties at its breakpoint (`0` at `3` itself, `1` above) is covered
by the almost-everywhere form: its payment at bid `5` is `3`. -/
example : myersonPayment (fun t => if (3 : ℝ) < t then 1 else 0) 5 = 3 := by
  have hfin : (MeasureTheory.volume.restrict (Set.Ioc 0 5)) {(3 : ℝ)} = 0 := by simp
  rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at hfin
  have hQ : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 5)),
      (fun t => if (3 : ℝ) < t then (1 : ℝ) else 0) t =
        0 + ∑ _k : Fin 1, (if (3 : ℝ) ≤ t then 1 else 0) := by
    filter_upwards [hfin] with t ht
    rw [Set.mem_singleton_iff] at ht
    by_cases h : (3 : ℝ) < t
    · simp [h, h.le]
    · have hlt : t < 3 := lt_of_le_of_ne (show t ≤ 3 by linarith) ht
      simp [h, not_le.mpr hlt]
  rw [myersonPayment_eq_sum_of_step 0 (fun _ => 3) (fun _ => 1) (fun _ => by norm_num)
    hQ (by norm_num) (by norm_num)]
  norm_num

#print axioms myersonPayment_eq_sum_of_step
#print axioms myersonPayment_eq_sum_of_step_of_forall
