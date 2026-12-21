/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Equality in absolute-value smoothing detects scores of a single sign.**
For a real score $f$ on the uniform bit cube and correlation $-1\le r\le1$, its noisy
absolute score dominates the absolute value of its noisy score at every input.
When $|r|<1$, equality at one input is equivalent to $f$ being everywhere nonnegative
or everywhere nonpositive. The same sign condition characterizes preservation of the
uniform mean of $|f|$. Zeros of $f$ are permitted in either case.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.34, p. 63, which states the pointwise inequality and, for
$-1<r<1$, that equality at every input holds exactly when $f$ is everywhere nonnegative or
everywhere nonpositive. That equality at a single input already forces this sign condition,
and the equivalent criterion through the mean of $|f|$, are derived here. -/
theorem noise_absolute_equality {n : ℕ} (f : BoolCube n → ℝ) (r : Set.Icc (-1 : ℝ) 1) :
    (∀ x, |boolNoiseOp r f x| ≤ boolNoiseOp r (fun y => |f y|) x) ∧
      (|((r : ℝ))| < 1 →
        let sign := (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)
        (∀ x, |boolNoiseOp r f x| = boolNoiseOp r (fun y => |f y|) x ↔ sign) ∧
          ((𝔼 x, |boolNoiseOp r f x|) = (𝔼 x, |f x|) ↔ sign)) := by
  let K (x y : BoolCube n) := ∏ i, (1+(r:ℝ)*cubeVal (x i)*cubeVal (y i))/2
  have absR (x y : BoolCube n) (i : Fin n) : |(r:ℝ)*cubeVal (x i)*cubeVal (y i)|=|(r:ℝ)|  := by
    simp [abs_mul]
  have nn x y : 0≤K x y := by
    apply prod_nonneg; intro i _; have e := absR x y i
    have b := neg_abs_le ((r:ℝ)*cubeVal (x i)*cubeVal (y i)); rw [e] at b
    linarith [(abs_le.mpr r.property : |(r:ℝ)|≤1)]
  have le x : |boolNoiseOp r f x|≤boolNoiseOp r (fun y => |f y|) x := by
    change |∑ y,K x y*f y|≤∑ y,K x y*|f y|
    exact (abs_sum_le_sum_abs _ _).trans_eq
      (sum_congr rfl fun y _ => by rw [abs_mul,abs_of_nonneg (nn x y)])
  refine ⟨le,?_⟩; intro interior sign
  have pos x y : 0<K x y := by
    apply prod_pos; intro i _; have e := absR x y i
    have b := neg_abs_le ((r:ℝ)*cubeVal (x i)*cubeVal (y i)); rw [e] at b; linarith
  have eq x : |boolNoiseOp r f x|=boolNoiseOp r (fun y => |f y|) x ↔ sign := by
    change |∑ y,K x y*f y|=∑ y,K x y*|f y| ↔ _
    constructor
    · intro h; rcases le_total 0 (∑ y,K x y*f y) with plus|minus
      · left; rw [abs_of_nonneg plus] at h
        have z : (∑ y,K x y*(|f y|-f y))=0 := by
          simp only [mul_sub,sum_sub_distrib]; linarith
        intro y; have t := (sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (nn x j) (sub_nonneg.mpr (le_abs_self _)))).mp z y (mem_univ y)
        exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (pos x y).ne'))
      · right; rw [abs_of_nonpos minus] at h
        have z : (∑ y,K x y*(|f y|+f y))=0 := by
          simp only [mul_add,sum_add_distrib]; linarith
        intro y; have t := (sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (nn x j) (by linarith [neg_abs_le (f j)]))).mp z y (mem_univ y)
        have e := (mul_eq_zero.mp t).resolve_left (pos x y).ne'; linarith [abs_nonneg (f y)]
    · rintro (h|h)
      · simp_rw [abs_of_nonneg (h _)]
        rw [abs_of_nonneg (sum_nonneg fun y _ => mul_nonneg (nn x y) (h y))]
      · simp_rw [abs_of_nonpos (h _),mul_neg,sum_neg_distrib]
        rw [abs_of_nonpos (sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (nn x y) (h y))]
  refine ⟨eq,?_⟩; rw [← expect_boolNoiseOp (r:ℝ) (fun y => |f y|)]
  constructor
  · intro h
    have z : (𝔼 x,(boolNoiseOp r (fun y => |f y|) x - |boolNoiseOp r f x|))=0 := by
      rw [expect_sub_distrib,h,sub_self]
    let x : BoolCube n := fun _ => false
    have e := (expect_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (le y))).mp z x (mem_univ x)
    exact (eq x).mp (sub_eq_zero.mp e).symm
  · intro h; exact expect_congr rfl fun x _ => (eq x).mpr h

end BooleanCube
