/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card

import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A random set of vertices that meets given sets well and does not increase a potential
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- Under the size and weight assumptions, some pivot set meets each lower set in at least half its
target and each upper set in at most `2θ M` vertices while respecting the exponential load bound.
-/
theorem exists_step_set {n : ℕ} (hn : 10 ≤ n) {θ M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 100 * Real.log n ≤ θ * M) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Lo : ι₁ → Finset (Fin n)) (Hi : ι₂ → Finset (Fin n)) (hι₁ : Fintype.card ι₁ ≤ n + 1)
    (hι₂ : Fintype.card ι₂ ≤ n) (hLo : ∀ i, 100 * Real.log n ≤ θ * #(Lo i))
    (hHi : ∀ i, (#(Hi i) : ℝ) ≤ M) (N : Fin n → Finset (Fin n)) (hN : ∀ v, #(N v) ≤ 3)
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (hw0 : 0 < ∑ v, w v) :
    ∃ S : Finset (Fin n), (∀ i, θ * #(Lo i) / 2 ≤ #(S ∩ Lo i)) ∧
      (∀ i, (#(S ∩ Hi i) : ℝ) ≤ 2 * (θ * M)) ∧
      ∑ v, w v * Real.exp (2 * #(S ∩ N v)) ≤
        (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ) * ∑ v, w v := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hM0 : 0 < θ * M := by linarith
  -- the unlikely events
  have htail : ∀ x : ℝ, 6 * Real.log n ≤ x → 2 * Real.exp (-x) ≤ 2 / (n : ℝ) ^ 6 := by
    intro x hx
    have h1 : Real.exp (-x) ≤ Real.exp (-(6 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(6 * Real.log n)) = 1 / (n : ℝ) ^ 6 := by
      rw [Real.exp_neg, one_div]
      congr 1
      rw [mul_comm, Real.exp_mul, Real.exp_log hn0]
      norm_cast
    rw [h2] at h1
    calc 2 * Real.exp (-x) ≤ 2 * (1 / (n : ℝ) ^ 6) := by gcongr
      _ = _ := by ring
  have hE1 : pr (univ : Finset (Fin n)) θ (fun S => ∃ i ∈ (univ : Finset ι₁),
      θ * #(Lo i) / 2 ≤ |(#(S ∩ Lo i) : ℝ) - θ * #(Lo i)|) ≤ (n + 1) * (2 / (n : ℝ) ^ 6) := by
    refine (pr_exists_le _ _ hθ0.le hθ1).trans ?_
    have h1 : ∀ i ∈ (univ : Finset ι₁), pr (univ : Finset (Fin n)) θ (fun S =>
        θ * #(Lo i) / 2 ≤ |(#(S ∩ Lo i) : ℝ) - θ * #(Lo i)|) ≤ 2 / (n : ℝ) ^ 6 := by
      intro i _
      have h2 := hLo i
      have h3 : 0 < θ * #(Lo i) := by linarith
      refine (pr_card_deviation (subset_univ _) hθ0.le hθ1 h3 le_rfl (by linarith)
        (by linarith)).trans (htail _ ?_)
      have h4 : (θ * #(Lo i) / 2) ^ 2 / (4 * (θ * #(Lo i))) = θ * #(Lo i) / 16 := by
        field_simp; ring
      rw [h4]; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    gcongr
    exact_mod_cast hι₁
  have hE2 : pr (univ : Finset (Fin n)) θ (fun S => ∃ i ∈ (univ : Finset ι₂),
      θ * M ≤ |(#(S ∩ Hi i) : ℝ) - θ * #(Hi i)|) ≤ n * (2 / (n : ℝ) ^ 6) := by
    refine (pr_exists_le _ _ hθ0.le hθ1).trans ?_
    have h1 : ∀ i ∈ (univ : Finset ι₂), pr (univ : Finset (Fin n)) θ (fun S =>
        θ * M ≤ |(#(S ∩ Hi i) : ℝ) - θ * #(Hi i)|) ≤ 2 / (n : ℝ) ^ 6 := by
      intro i _
      refine (pr_card_deviation (subset_univ _) hθ0.le hθ1 hM0
        (mul_le_mul_of_nonneg_left (hHi i) hθ0.le) hM0 (by linarith)).trans (htail _ ?_)
      have h4 : (θ * M) ^ 2 / (4 * (θ * M)) = θ * M / 4 := by field_simp
      rw [h4]; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    gcongr
  set Bad : Finset (Fin n) → Prop := fun S =>
    (∃ i ∈ (univ : Finset ι₁), θ * #(Lo i) / 2 ≤ |(#(S ∩ Lo i) : ℝ) - θ * #(Lo i)|) ∨
      ∃ i ∈ (univ : Finset ι₂), θ * M ≤ |(#(S ∩ Hi i) : ℝ) - θ * #(Hi i)| with hBad
  have hbad : pr (univ : Finset (Fin n)) θ Bad ≤ 1 / (n : ℝ) ^ 2 := by
    refine (pr_or_le hθ0.le hθ1).trans ((add_le_add hE1 hE2).trans ?_)
    have h1 : ((n : ℝ) + 1) * (2 / (n : ℝ) ^ 6) + n * (2 / (n : ℝ) ^ 6) =
        (4 * n + 2) / (n : ℝ) ^ 6 := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (n : ℝ) ^ 6 = n ^ 4 * n ^ 2 := by ring
    have h3 : 4 * (n : ℝ) + 2 ≤ n ^ 4 := by
      calc 4 * (n : ℝ) + 2 ≤ n * n := by nlinarith
        _ = n ^ 2 := by ring
        _ ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [h2, one_mul]
    gcongr
  -- the expected potential
  set W := ∑ v, w v with hW
  have hpot : ex (univ : Finset (Fin n)) θ (fun S => ∑ v, w v * Real.exp (2 * #(S ∩ N v))) ≤
      Real.exp (20 * θ) * W := by
    have h1 : ex (univ : Finset (Fin n)) θ (fun S => ∑ v, w v * Real.exp (2 * #(S ∩ N v))) =
        ∑ v, w v * ex (univ : Finset (Fin n)) θ fun S => Real.exp (2 * #(S ∩ N v)) := by
      unfold ex
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun S _ => by ring
    rw [h1, hW, mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw v)
    rw [ex_exp_card, univ_inter]
    have h2 : Real.exp 2 ≤ 7.4 := by
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := Real.exp_one_lt_d9
      have h5 := Real.exp_pos 1
      rw [h3]; nlinarith
    have h3 : 0 ≤ Real.exp 2 - 1 := by linarith [Real.add_one_le_exp 2]
    have h4 : 1 + θ * (Real.exp 2 - 1) ≤ Real.exp (6.4 * θ) := by
      have h5 := Real.add_one_le_exp (6.4 * θ)
      have h6 : θ * (Real.exp 2 - 1) ≤ θ * 6.4 := by gcongr; linarith
      linarith
    calc (1 + θ * (Real.exp 2 - 1)) ^ #(N v) ≤ (1 + θ * (Real.exp 2 - 1)) ^ 3 :=
          pow_le_pow_right₀ (by have := mul_nonneg hθ0.le h3; linarith) (hN v)
      _ ≤ Real.exp (6.4 * θ) ^ 3 := by gcongr
      _ = Real.exp (3 * (6.4 * θ)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (20 * θ) := Real.exp_le_exp.mpr (by linarith)
  -- a good set exists
  have hc : 0 < (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ) * W := by positivity
  set c := (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ) * W with hcdef
  by_contra hno
  push Not at hno
  have hall : ∀ S : Finset (Fin n), c * (1 + -1 * if Bad S then 1 else 0) ≤
      ∑ v, w v * Real.exp (2 * #(S ∩ N v)) := by
    intro S
    have h0 : 0 ≤ ∑ v, w v * Real.exp (2 * #(S ∩ N v)) :=
      sum_nonneg fun v _ => mul_nonneg (hw v) (Real.exp_pos _).le
    by_cases hS : Bad S
    · rw [ite_eq_left hS]; simpa using h0
    · rw [ite_eq_right hS]
      simp only [hBad, not_or, not_exists, not_and, not_le] at hS
      refine le_trans (by linarith) (hno S (fun i => ?_) fun i => ?_).le
      · have := (abs_lt.mp (hS.1 i (mem_univ i))).1; linarith
      · have h1 := (abs_lt.mp (hS.2 i (mem_univ i))).2
        have h2 := mul_le_mul_of_nonneg_left (hHi i) hθ0.le
        linarith
  have h1 := (ex_mono (E := (univ : Finset (Fin n))) hθ0.le hθ1 fun S _ => hall S).trans hpot
  rw [ex_const_mul, ex_add, ex_const, ex_const_mul] at h1
  have h2 : ex (univ : Finset (Fin n)) θ (fun S => if Bad S then 1 else 0) ≤ 1 / (n : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) hbad
    rw [pr_eq_ex]
    congr!
  have h3 : c * (1 - 1 / (n : ℝ) ^ 2) ≤ Real.exp (20 * θ) * W := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h1
    linarith
  have hEW : 0 < Real.exp (20 * θ) * W := by positivity
  have h4 : c * (1 - 1 / (n : ℝ) ^ 2) =
      Real.exp (20 * θ) * W * ((1 + 2 / (n : ℝ) ^ 2) * (1 - 1 / (n : ℝ) ^ 2)) := by
    rw [hcdef]; ring
  have hx : 0 < 1 / (n : ℝ) ^ 2 := by positivity
  have hx' : 1 / (n : ℝ) ^ 2 ≤ 1 / 100 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have h5 : 1 < (1 + 2 / (n : ℝ) ^ 2) * (1 - 1 / (n : ℝ) ^ 2) := by
    have h6 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
    rw [h6]
    nlinarith
  rw [h4] at h3
  nlinarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
