/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CrossRankMinimumFrontier
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The case in a comparison experiment can be different without altering
-- either one-case read. Sum over the two independent case ranks to check
-- the strict increase in the shared-control win probability.
example :
    let p : Fin 4 → ℚ := ![3/8,1/8,1/8,3/8]
    let q : Fin 4 → ℚ := ![17/48,9/48,3/48,19/48]
    let one := fun (v : Fin 4 → ℚ) (k : ℕ) => ∑ i,v i*((i.val:ℚ)/3)^k
    let two := fun (v : Fin 4 → ℚ) => ∑ i,∑ j,v i*v j*(min i.val j.val:ℕ)/3
    one p 1=one q 1 ∧ one p 2=one q 2 ∧ two p<two q := by
  norm_num [Fin.sum_univ_succ]

-- At five possible ranks there is an immediate change from uniqueness to a
-- continuum: for arbitrarily small radius e, each direction on this arc has
-- the same first two reads AND the same strictly larger two-case win rate.
open Real in
example (e : ℝ) (small : e∈Set.Ioo (0:ℝ) (1/100)) :
    ∃ p : ℝ → Fin 5 → ℝ,(∀ t∈Set.Ioo (0:ℝ) 1,(∀ i,0<p t i) ∧ (∑ i,p t i)=1 ∧
      (∑ i,p t i*(i.val:ℝ)/4)=1/2 ∧ (∑ i,p t i*((i.val:ℝ)/4)^2)=3/8 ∧
      (∑ j : Fin 4,(∑ i,if j.val < i.val then p t i else 0)^2)/4=3/10+e^2) ∧
      ∀ t u,p t=p u → t=u := by
  let y := fun t : ℝ => e*sqrt ((1-t^2)/5)
  let p := fun t => (![1/5-e*t-y t,1/5+2*e*t+4*y t,1/5-6*y t,
    1/5-2*e*t+4*y t,1/5+e*t-y t] : Fin 5 → ℝ)
  refine ⟨p,?_,?_⟩
  · intro t ht; have pe := small.1; have et := mul_pos pe ht.1
    have bound := mul_lt_of_lt_one_right pe ht.2
    have rad : 0≤(1-t^2)/5 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (by linarith only [ht.1] : 0≤1+t)]
    have sq := sq_sqrt rad; have non := sqrt_nonneg ((1-t^2)/5)
    have cap : sqrt ((1-t^2)/5)≤1 :=
      (sqrt_le_iff).mpr ⟨by norm_num,by nlinarith only [sq_nonneg t]⟩
    have yp : 0≤y t := mul_nonneg pe.le non
    have yc : y t≤e := (mul_le_mul_of_nonneg_left cap pe.le).trans_eq (mul_one e)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp [p] <;> linarith only [yp,yc,et,bound,small.2]
    · norm_num [p,Fin.sum_univ_succ]; ring
    · norm_num [p,Fin.sum_univ_succ]; ring
    · norm_num [p,Fin.sum_univ_succ]; ring
    · have ys : (y t)^2=e^2*((1-t^2)/5) := by dsimp only [y]; rw [mul_pow,sq]
      norm_num [p,Fin.sum_univ_succ]; linear_combination 5*ys
  · intro t u eq; have l := congrFun eq 0; have r := congrFun eq 4
    dsimp [p] at l r; apply mul_left_cancel₀ small.1.ne'; linarith only [l,r]
