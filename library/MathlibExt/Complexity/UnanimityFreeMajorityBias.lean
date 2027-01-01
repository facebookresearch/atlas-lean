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
open Finset Set
open scoped BigOperators

/-- **A pairwise-fair panel can heavily favor one majority even with unanimity forbidden.**
Take an odd panel of $m+2$ signs, $m\ge3$. Its signed total $s$ cannot be zero, and
excluding unanimity restricts it to $[-m,m]$. Fair pairwise-independent coordinates
give mean zero and second moment $m+2$. The least possible negative-majority mass is
$1/m$. At equality only the three totals $-m,1,m$ can occur. The exhibited histogram
lifts to exchangeable signs by choosing a uniform pattern on each indicated layer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, treats a vote aggregation rule as a Boolean
function. The extremal majority law under a unanimity exclusion is proved here. -/
theorem unanimity_free_majority_bias (j : ℕ) (hj : 0 < j) :
    let m : ℝ := 2*(j:ℝ)+1
    let W := (![1/m,1-1/(m-1),1/(m*(m-1))] : Fin 3 → ℝ)
    let S := (![-m,1,m] : Fin 3 → ℝ)
    (∀ i,0<W i) ∧ (∑ i,W i)=1 ∧ (∑ i,W i*S i)=0 ∧ (∑ i,W i*(S i)^2)=m+2 ∧
      (∑ i,if S i<0 then W i else 0)=1/m ∧
      ∀ {I : Type} [Fintype I] (w x : I → ℝ),(∀ i,0≤w i) → (∑ i,w i)=1 →
        (∀ i,x i∈Icc (-m) (-1) ∨ x i∈Icc 1 m) → (∑ i,w i*x i)=0 → (∑ i,w i*(x i)^2)=m+2 →
        let F := ∑ i,if x i<0 then w i else 0
        1/m≤F ∧ (F=1/m ↔ ∀ i,0<w i → x i= -m ∨ x i=1 ∨ x i=m) := by
  intro m W S; have jj : 1≤(j:ℝ) := by exact_mod_cast hj
  have big : 3≤m := by dsimp only [m]; linarith only [jj]
  have pm : 0<m := by linarith only [big]
  have d : 1<m-1 := by linarith only [big]
  have pd := zero_lt_one.trans d
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> dsimp [W] <;>
      first | positivity | exact sub_pos.mpr ((div_lt_one pd).mpr d)
  · rw [Fin.sum_univ_three]; dsimp [W]; field_simp [pm.ne',pd.ne']; ring
  · rw [Fin.sum_univ_three]; dsimp [W,S]; field_simp [pm.ne',pd.ne']; ring
  · rw [Fin.sum_univ_three]; dsimp [W,S]; field_simp [pm.ne',pd.ne']; ring
  · rw [Fin.sum_univ_three]; simp [S,W,pm,pm.not_gt]
  · intro I _ w x pw unit box mean var F
    let D := 2*m*(m+1); have pos : 0<D := by dsimp only [D]; positivity
    let G := fun v : ℝ => (if v<0 then D else 0)-(v-1)*(v-m)
    have gap i : 0≤G (x i) ∧ (G (x i)=0 ↔ x i= -m ∨ x i=1 ∨ x i=m) := by
      rcases box i with b|b
      · have neg : x i<0 := by linarith only [b.2]
        dsimp only [G]; rw [ite_eq_left neg]
        have f : D-(x i-1)*(x i-m)=(x i+m)*(2*m+1-x i) := by dsimp only [D]; ring
        rw [f]; have e : 0<2*m+1-x i := by linarith only [pm,neg]
        refine ⟨mul_nonneg (by linarith only [b.1]) e.le,?_⟩
        rw [mul_eq_zero,or_iff_left e.ne']; constructor
        · exact fun h => Or.inl (by linarith only [h])
        · rintro (h|h|h) <;> linarith only [h,neg,pm]
      · have p : ¬x i<0 := by linarith only [b.1]
        dsimp only [G]; rw [ite_eq_right p]
        have f : 0-(x i-1)*(x i-m)=(x i-1)*(m-x i) := by ring
        rw [f]; refine ⟨mul_nonneg (sub_nonneg.mpr b.1) (sub_nonneg.mpr b.2),?_⟩
        rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]; constructor
        · rintro (h|h); exacts [Or.inr (Or.inl h),Or.inr (Or.inr h.symm)]
        · rintro (h|h|h); exacts [by linarith only [h,b.1,pm],Or.inl h,Or.inr h.symm]
    have id i : w i*G (x i)=D*(if x i<0 then w i else 0)-w i*(x i)^2+(m+1)*(w i*x i)-m*w i := by
      dsimp only [G]; split_ifs <;> ring
    have total : ∑ i,w i*G (x i)=D*F-(2*m+2) := by
      simp_rw [id]; rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,
        unit,mean,var]; dsimp only [F]; ring
    have cost : D*(1/m)=2*m+2 := by dsimp only [D]; field_simp
    have low := sum_nonneg (s := univ) fun i _ => mul_nonneg (pw i) (gap i).1
    refine ⟨(mul_le_mul_iff_right₀ pos).mp (by linarith only [total,cost,low]),?_⟩
    constructor
    · intro eq i pi; have le := single_le_sum (f := fun i => w i*G (x i))
          (fun j _ => mul_nonneg (pw j) (gap j).1) (mem_univ i)
      rw [total,eq,cost,sub_self] at le
      exact (gap i).2.mp (le_antisymm (nonpos_of_mul_nonpos_right le pi) (gap i).1)
    · intro contacts; have zero : ∑ i,w i*G (x i)=0 := by
        apply sum_eq_zero; intro i _; rcases (pw i).eq_or_lt with e|e
        · rw [←e,zero_mul]
        · rw [(gap i).2.mpr (contacts i e),mul_zero]
      exact mul_left_cancel₀ pos.ne' (by linarith only [zero,total,cost])

end MathlibExt.Probability
