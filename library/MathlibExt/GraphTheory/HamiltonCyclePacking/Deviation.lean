/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Deviations of the size of a random set
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α : Type*} [DecidableEq α]

/-- The exponential moment of the selected count in `T` is `(1 + ρ (exp t - 1)) ^ #(E ∩ T)` under
the product weights on `E`. -/
theorem ex_exp_card (ρ t : ℝ) (E T : Finset α) :
    ex E ρ (fun S => Real.exp (t * #(S ∩ T))) = (1 + ρ * (Real.exp t - 1)) ^ #(E ∩ T) := by
  induction E using Finset.induction_on with
  | empty => simp [ex]
  | insert e E he ih =>
    rw [ex_insert he]
    by_cases h : e ∈ T
    · have h1 : ex E ρ (fun S => Real.exp (t * #(insert e S ∩ T))) =
          Real.exp t * ex E ρ fun S => Real.exp (t * #(S ∩ T)) := by
        rw [← ex_const_mul]
        refine ex_congr fun S hS => ?_
        rw [insert_inter_of_mem h, card_insert_of_notMem fun h2 => he (hS (mem_inter.mp h2).1),
          ← Real.exp_add]
        push_cast
        ring_nf
      rw [h1, ih, insert_inter_of_mem h, card_insert_of_notMem fun h2 => he (mem_inter.mp h2).1,
        pow_succ]
      ring
    · have h1 : ex E ρ (fun S => Real.exp (t * #(insert e S ∩ T))) =
          ex E ρ fun S => Real.exp (t * #(S ∩ T)) :=
        ex_congr fun S _ => by rw [insert_inter_of_notMem h]
      rw [h1, ih, insert_inter_of_notMem h]
      ring

/-- For `T ⊆ E`, `0 ≤ ρ ≤ 1`, `M ≥ ρ * #T` and `0 < s ≤ 2M`, the probability of a deviation of at
least `s` from `ρ * #T` in the selected count is at most `2 exp (-s² / (4M))`. -/
theorem pr_card_deviation {E T : Finset α} (hT : T ⊆ E) {ρ M s : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hM0 : 0 < M) (hM : ρ * #T ≤ M) (hs0 : 0 < s) (hs : s ≤ 2 * M) :
    pr E ρ (fun S => s ≤ |(#(S ∩ T) : ℝ) - ρ * #T|) ≤ 2 * Real.exp (-(s ^ 2 / (4 * M))) := by
  classical
  set t := s / (2 * M) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hs
  have hmom (u : ℝ) (hu : |u| ≤ 1) (hu2 : u ^ 2 = t ^ 2) :
      ex E ρ (fun S => Real.exp (u * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s)) ≤
        Real.exp (-(s ^ 2 / (4 * M))) := by
    have h2 : ex E ρ (fun S => Real.exp (u * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s)) =
        Real.exp (-(u * (ρ * #T)) - t * s) * ex E ρ fun S => Real.exp (u * #(S ∩ T)) := by
      rw [← ex_const_mul]
      refine ex_congr fun S _ => ?_
      rw [← Real.exp_add]; ring_nf
    rw [h2, ex_exp_card, inter_eq_right.mpr hT]
    have h3 : 1 + ρ * (Real.exp u - 1) ≤ Real.exp (ρ * (u + u ^ 2)) := by
      have h4 : Real.exp u - 1 ≤ u + u ^ 2 := by
        have := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)
        linarith [this.2]
      have h5 := Real.add_one_le_exp (ρ * (u + u ^ 2))
      have h6 := mul_le_mul_of_nonneg_left h4 h0
      linarith
    have h3' : 0 ≤ 1 + ρ * (Real.exp u - 1) := by
      have := Real.exp_pos u
      nlinarith
    calc _ ≤ Real.exp (-(u * (ρ * #T)) - t * s) * Real.exp (ρ * (u + u ^ 2)) ^ #T := by gcongr
      _ = Real.exp (t ^ 2 * (ρ * #T) - t * s) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← hu2]; ring_nf
      _ ≤ Real.exp (t ^ 2 * M - t * s) := by gcongr
      _ = _ := by congr 1; rw [ht]; field_simp; ring
  have h2 : pr E ρ (fun S => s ≤ |(#(S ∩ T) : ℝ) - ρ * #T|) ≤
      ex E ρ fun S => Real.exp (t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s) +
        Real.exp (-t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s) := by
    rw [pr_eq_ex]
    refine ex_mono h0 h1 fun S _ => ?_
    by_cases h : s ≤ |(#(S ∩ T) : ℝ) - ρ * #T|
    · rw [ite_eq_left h]
      rcases le_abs.mp h with h3 | h3
      · have h4 : 1 ≤ Real.exp (t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s) := by
          rw [Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left h3 ht0.le
          linarith
        have := Real.exp_pos (-t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s)
        linarith
      · have h4 : 1 ≤ Real.exp (-t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s) := by
          rw [Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left h3 ht0.le
          linarith
        have := Real.exp_pos (t * ((#(S ∩ T) : ℝ) - ρ * #T) - t * s)
        linarith
    · rw [ite_eq_right h]
      positivity
  rw [ex_add] at h2
  have h3 := hmom t (by rw [abs_of_pos ht0]; exact ht1) rfl
  have h4 := hmom (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht1) (by ring)
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
