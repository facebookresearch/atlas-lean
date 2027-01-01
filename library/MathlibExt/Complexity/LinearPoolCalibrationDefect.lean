/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma mixSum {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (a : J → ℝ)
    (f : J → I → ℝ) : (∑ x, w x * ∑ j, a j * f j x) = ∑ j, a j * ∑ x, w x * f j x := by
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro x _; ring

/-- **Disagreement among individually calibrated forecasts forces miscalibration
of their positive linear pool.**
On a finite space with positive state weights, let a nonempty collection of forecasts
be individually calibrated for the same real outcome. Average them with positive
weights summing to one. For every centering constant, the cross moment of the pooled
residual with the centered pool equals the state-weighted sum of the within-state
mean squared disagreements with the pool.
The pool is calibrated exactly when every forecast coincides with it at every state.
For $h$ equal to the conditional mean of the outcome given the pooled value, the weighted
squared adjustment times the centered second moment of the pool bounds the square of the
disagreement from above. All state-weighted sums may use unnormalized weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.17(a), p. 237, asks about conditional means under successive
reveals. The calibration defect and disagreement criterion for weighted pooling are proved here. -/
theorem linear_pool_calibration_defect {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (w : I → ℝ) (pw : ∀ x, 0 < w x) (a : J → ℝ) (pa : ∀ j, 0 < a j) (sum : (∑ j, a j) = 1)
    (y : I → ℝ) (p : J → I → ℝ)
    (cal : ∀ j (g : ℝ → ℝ), (∑ x, w x * ((y x - p j x) * g (p j x))) = 0) :
    let M := fun x => ∑ j,a j*p j x
    let D := ∑ x,w x*∑ j,a j*(p j x-M x)^2
    (∀ c : ℝ,(∑ x,w x*((y x-M x)*(M x-c)))=D) ∧
      ((∀ g : ℝ → ℝ,(∑ x,w x*((y x-M x)*g (M x)))=0) ↔ ∀ j x,p j x=M x) ∧
      ∀ (h : ℝ → ℝ),(∀ g : ℝ → ℝ,(∑ x,w x*((y x-h (M x))*g (M x)))=0) → ∀ c : ℝ,
        D^2≤(∑ x,w x*(h (M x)-M x)^2)*(∑ x,w x*(M x-c)^2) := by
  classical
  intro M D
  have cross c : (∑ x,w x*((y x-M x)*(M x-c)))=D := by
    have point x : (y x-M x)*(M x-c)=
        (∑ j,a j*((y x-p j x)*(p j x-c)))+∑ j,a j*(p j x-M x)^2 := by
      rw [←sum_add_distrib]; symm
      calc
        _ = ∑ j,((a j*p j x)*(y x-2*M x+c)+a j*((M x)^2-y x*c)) := by
          apply sum_congr rfl; intro j _; ring
        _ = _ := by rw [sum_add_distrib,←sum_mul,←sum_mul,sum,one_mul]; change M x* _+_=_; ring
    dsimp only [D]; simp_rw [point,mul_add,sum_add_distrib]; rw [mixSum]
    have z j := cal j (fun s => s-c); simp_rw [z,mul_zero,sum_const_zero,zero_add]
  refine ⟨cross,⟨?_,?_⟩,?_⟩
  · intro cm j x; have e := cross 0; rw [show (∑ x,w x*((y x-M x)*(M x-0)))=0 from
        cm (fun s => s-0)] at e
    have term x j : 0≤a j*(p j x-M x)^2 := mul_nonneg (pa _).le (sq_nonneg _)
    have zx := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (pw x).le
      (sum_nonneg (fun j _ => term x j)))).mp e.symm x (mem_univ _)
    have zz := (mul_eq_zero.mp zx).resolve_left (pw _).ne'
    have zj := (sum_eq_zero_iff_of_nonneg (fun j _ => term x j)).mp zz j (mem_univ _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
      ((mul_eq_zero.mp zj).resolve_left (pa j).ne'))
  · intro eq g; let j : J := Classical.arbitrary J; simpa only [eq] using cal j g
  · intro h oth c
    have z := oth (fun s => s-c)
    have e : (∑ x,w x*((h (M x)-M x)*(M x-c)))=D := by
      rw [←cross c]; apply sub_eq_zero.mp; rw [←sum_sub_distrib]
      calc
        _ = -(∑ x,w x*((y x-h (M x))*(M x-c))) := by
          rw [←sum_neg_distrib]; apply sum_congr rfl; intro x _; ring
        _ = 0 := by rw [z,neg_zero]
    rw [←e]; apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _; exact mul_nonneg (pw _).le (sq_nonneg _)
    · intro x _; exact mul_nonneg (pw _).le (sq_nonneg _)
    · intro x _; nlinarith only [show (w x*((h (M x)-M x)*(M x-c)))^2=
          (w x*(h (M x)-M x)^2)*(w x*(M x-c)^2) by ring]

end MathlibExt.Probability
