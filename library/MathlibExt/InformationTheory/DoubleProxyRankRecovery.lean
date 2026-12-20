/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Two imperfect proxy labels recover true rank concordance at known prevalence.**
Use an antisymmetric ranking score between two feature values, giving tied pairs zero. At each
true class, the proxies are independent of one another and of the feature. Both proxies have
higher positive rates in the positive class. The product of their unnormalized concordances,
divided by their covariance and the class-indicator variance, is the squared true concordance.
Its sign is the sign given by either proxy. The two proxies' error rates need not be known.
For ordinary signed wins the true concordance is twice the tie-adjusted AUC minus one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331 (binary labels and score-based testing).
Proved here: rank-score recovery using proxy agreement and the known class fraction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem double_proxy_rank_recovery {ι : Type*} [Fintype ι] (f g : ι → ℝ) (k : ι → ι → ℝ)
    (anti : ∀ i j, k i j = -k j i) (p s t a b : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (st : t < s) (ab : b < a) :
    let R := fun (x y : ι → ℝ) => ∑ i,∑ j,x i*y j*k i j
    let score := fun u v : ℝ => R (fun i => p*u*f i+(1-p)*v*g i)
      (fun j => p*(1-u)*f j+(1-p)*(1-v)*g j)
    let pos := fun u v : ℝ => p*u+(1-p)*v
    let C := p*s*a+(1-p)*t*b-pos s t*pos a b
    let V := p*(1-p); let X := score s t; let Y := score a b; let D := R f g
    0<C ∧ X=V*(s-t)*D ∧ Y=V*(a-b)*D ∧ D^2=X*Y/(V*C) ∧
      (D=0 ↔ X=0 ∧ Y=0) ∧ D=(if X<0 then -1 else 1)*sqrt (X*Y/(V*C)) := by
  intro R score pos C V X Y D
  have flip (x y : ι → ℝ) : R x y= -R y x := by
    dsimp only [R]; rw [sum_comm,←sum_neg_distrib]; apply sum_congr rfl; intro j _
    rw [←sum_neg_distrib]; apply sum_congr rfl; intro i _; rw [anti i j]; ring
  have diag (x : ι → ℝ) : R x x=0 := by linarith only [flip x x]
  have lin (x y z : ι → ℝ) (u v : ℝ) : R (fun i => u*x i+v*y i) z=u*R x z+v*R y z := by
    dsimp only [R]; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro j _; ring
  have right (x y z : ι → ℝ) (u v : ℝ) : R z (fun i => u*x i+v*y i)=u*R z x+v*R z y := by
    rw [flip z,lin,flip x z,flip y z]; ring
  have law u v : score u v=V*(u-v)*D := by
    dsimp only [score,V,D]; rw [lin,right,right,diag,diag,flip g f]; ring
  have vp : 0<V := mul_pos hp.1 (sub_pos.mpr hp.2)
  have cf : C=V*(s-t)*(a-b) := by dsimp only [C,pos,V]; ring
  have cp : 0<C := cf ▸ mul_pos (mul_pos vp (sub_pos.mpr st)) (sub_pos.mpr ab)
  have x : X=V*(s-t)*D := law s t; have y : Y=V*(a-b)*D := law a b
  have xx := mul_pos vp (sub_pos.mpr st)
  have sq : D^2=X*Y/(V*C) := (eq_div_iff (mul_pos vp cp).ne').mpr (by rw [cf,x,y]; ring)
  refine ⟨cp,x,y,sq,?_,?_⟩
  · constructor
    · intro z; rw [x,y,z]; simp
    · intro z; exact (mul_eq_zero.mp (x.symm.trans z.1)).resolve_left xx.ne'
  · rw [←sq,sqrt_sq_eq_abs]; by_cases neg : D<0
    · rw [ite_eq_left (x ▸ mul_neg_of_pos_of_neg xx neg),abs_of_neg neg]; ring
    · rw [ite_eq_right (not_lt.mpr (x ▸ mul_nonneg xx.le (le_of_not_gt neg))),
        abs_of_nonneg (le_of_not_gt neg)]; ring

end InformationTheory
