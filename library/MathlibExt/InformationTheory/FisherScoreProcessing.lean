/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **A fixed observation channel loses the conditional variation of the score.**
Follow a differentiable real parameter path through positive input probabilities on a finite
input alphabet. Pass the input through a fixed stochastic matrix to a finite output space,
with all output masses positive at the parameter in question. For each law its score is the
derivative of the log mass, and its directional Fisher information is the mean squared score.
The input information minus the output information equals the expected squared difference
of their scores under the joint law. Thus processing cannot increase this information, with
equality exactly when the two scores coincide on every positive transition. Channel zeros
are allowed. The parameter path can be any direction in a larger parameter space.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.46(a–b), p. 184. The exercise asks for a Fisher matrix
inequality and equality under sufficiency. The directional finite-law identity, the squared
score-loss expression and the precise equality criterion along a parameter path are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fisher_score_processing {X Y : Type*} [Fintype X] [Fintype Y]
    (p : ℝ → X → ℝ) (K : X → Y → ℝ) (t : ℝ) (v : X → ℝ)
    (hp : ∀ s x, 0 < p s x) (pn : ∀ s, ∑ x, p s x = 1)
    (dp : ∀ x, HasDerivAt (fun s => p s x) (v x) t)
    (hk : ∀ x y, 0 ≤ K x y) (kn : ∀ x, ∑ y, K x y = 1)
    (out : ∀ y, 0 < ∑ x, p t x * K x y) :
    let q := fun s y => ∑ x, p s x * K x y
    let a := fun x => deriv (fun s => log (p s x)) t
    let b := fun y => deriv (fun s => log (q s y)) t
    let J := ∑ x, p t x * a x ^ 2
    let H := ∑ y, q t y * b y ^ 2
    (∑ y, q t y) = 1 ∧ J - H = ∑ y, ∑ x, p t x * K x y * (a x - b y) ^ 2 ∧
      H ≤ J ∧ (J = H ↔ ∀ x y, 0 < K x y → a x = b y) := by
  intro q a b J H
  have ac x : p t x * a x = v x := by
    change p t x * deriv _ t = _; rw [((dp x).log (hp t x).ne').deriv]
    field_simp [(hp t x).ne']
  have qt y : HasDerivAt (fun s => q s y) (∑ x, v x * K x y) t :=
    HasDerivAt.fun_sum fun x _ => (dp x).mul_const (K x y)
  have bc y : q t y * b y = ∑ x, v x * K x y := by
    dsimp only [b]; rw [((qt y).log (out y).ne').deriv]
    have nz : q t y ≠ 0 := (out y).ne'; field_simp [nz]
  let w := fun x y => p t x * K x y
  have wa y : (∑ x, w x y * a x) = q t y * b y := by
    rw [bc]; apply sum_congr rfl; intro x _; dsimp [w]; rw [mul_right_comm,ac]
  have m x : ∑ y, w x y = p t x := by dsimp [w]; rw [← mul_sum,kn,mul_one]
  have d x y : w x y * (a x-b y)^2 = w x y * (a x)^2 - 2*(w x y*a x)*b y+w x y*(b y)^2 := by ring
  have iden : (∑ y, ∑ x, w x y * (a x-b y)^2) = J-H := by
    simp only [d,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,wa]
    have a2 : (∑ y, ∑ x, w x y*(a x)^2) = J := by rw [sum_comm]; simp_rw [← sum_mul,m]; rfl
    rw [a2]; dsimp only [H]; change _- (∑ y, 2*(q t y*b y)*b y) + _ = _
    have h y : 2*(q t y*b y)*b y=2*(q t y*b y^2) := by ring
    simp_rw [h,← mul_sum]; ring
  have nz x y : 0 ≤ w x y*(a x-b y)^2 := mul_nonneg (mul_nonneg (hp _ _).le (hk _ _)) (sq_nonneg _)
  have nn := sum_nonneg (s := univ) fun y _ => sum_nonneg (s := univ) fun x _ => nz x y
  refine ⟨?_,iden.symm,by linarith,?_⟩
  · dsimp only [q]; rw [sum_comm]; simp_rw [← mul_sum,kn,mul_one,pn]
  · constructor
    · intro e x y k; have ub := single_le_sum (fun i _ => nz i y) (mem_univ x)
      have ub' := single_le_sum (fun j _ => sum_nonneg (s := univ) (fun i _ => nz i j)) (mem_univ y)
      have val : w x y*(a x-b y)^2 = 0 := le_antisymm (by linarith) (nz x y)
      rcases mul_eq_zero.mp val with v|v
      · exact ((mul_pos (hp _ _) k).ne' v).elim
      · nlinarith
    · intro e; have zero x y : w x y*(a x-b y)^2=0 := by
        rcases (hk x y).eq_or_lt with k|k
        · simp [w,← k]
        · simp [e x y k]
      simp only [zero,sum_const_zero] at iden; linarith

end InformationTheory
