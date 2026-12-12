/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Asymmetric ranking errors can reverse the precision benefit of ranked-pair sampling.**
Measure a judged-low observation from one pair and a judged-high observation from another.
The underlying ordered pair has centered means $-d,d$ ($d>0$), and centered second moments
$S-K,S+K$. The two selections have positive ranking advantages $A,B$: conditional on the pair
values, the two rankings are independent and correct with probabilities $(1+A)/2$ and
$(1+B)/2$, respectively. To stay unbiased the low observation must receive weight
$B/(A+B)$. For independent pairs the variance saved over two ordinary draws has an
explicit sign test; with symmetric second moments gains need not survive unequal error rates.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178 (ordering independent observations).
Proved here: the required weighting and the precision crossover for imperfect ranks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem imperfect_rank_pair_design {ι : Type*} [Fintype ι] (p l h : ι → ℝ)
    (A B d S K : ℝ) (ap : 0 < A) (bp : 0 < B) (dp : 0 < d)
    (ml : ∑ i, p i * l i = -d) (mh : ∑ i, p i * h i = d)
    (vl : ∑ i, p i * l i ^ 2 = S - K) (vh : ∑ i, p i * h i ^ 2 = S + K) :
    let M := fun (a : ℝ) (x y : ι → ℝ) (j : ℕ) =>
      ∑ i,p i*((1+a)/2*(x i)^j+(1-a)/2*(y i)^j)
    let mean := fun t : ℝ => t*M A l h 1+(1-t)*M B h l 1
    let risk := fun t : ℝ => t^2*M A l h 2+(1-t)^2*M B h l 2+
      2*t*(1-t)*M A l h 1*M B h l 1
    let T := B/(A+B); let G := 4*(A*B*d)^2-(A-B)^2*S-2*A*B*(A-B)*K
    (∀ t : ℝ,mean t=0 ↔ t=T) ∧ (S/2-risk T)*(2*(A+B)^2)=G ∧
      (risk T<S/2 ↔ 0<G) ∧ (K=0 → (risk T<S/2 ↔ (A-B)^2*S<4*(A*B*d)^2)) ∧
      (A=B → T=1/2 ∧ S/2-risk T=A^2*d^2/2) := by
  intro M mean risk T G
  have lin a (x y : ι → ℝ) j : M a x y j=(1+a)/2*(∑ i,p i*x i^j)+(1-a)/2*(∑ i,p i*y i^j) := by
    dsimp only [M]; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have m₁ : M A l h 1= -A*d := by rw [lin]; simp only [pow_one,ml,mh]; ring
  have m₂ : M B h l 1=B*d := by rw [lin]; simp only [pow_one,ml,mh]; ring
  have s₁ : M A l h 2=S-A*K := by rw [lin,vl,vh]; ring
  have s₂ : M B h l 2=S+B*K := by rw [lin,vl,vh]; ring
  have den := add_pos ap bp
  have unique t : mean t=0 ↔ t=T := by
    dsimp only [mean,T]; rw [m₁,m₂,eq_div_iff den.ne']; constructor
    · intro z; apply mul_right_cancel₀ dp.ne'; linarith only [z]
    · intro eq; linear_combination -d*eq
  have price : (S/2-risk T)*(2*(A+B)^2)=G := by
    dsimp only [risk]; rw [s₁,s₂,m₁,m₂]; dsimp only [G,T]; field_simp; ring
  have gain : risk T<S/2 ↔ 0<G := by
    rw [←price]; have pp : 0<2*(A+B)^2 := by positivity
    constructor
    · intro q; exact mul_pos (sub_pos.mpr q) pp
    · intro q; exact sub_pos.mp (pos_of_mul_pos_left q pp.le)
  refine ⟨unique,price,gain,?_,?_⟩
  · rintro rfl; rw [gain]; dsimp only [G]; constructor <;> intro q <;> linarith only [q]
  · rintro rfl; have th : T=1/2 := by dsimp only [T]; field_simp; ring
    refine ⟨th,?_⟩; rw [th]; dsimp only [risk]; rw [s₁,s₂,m₁,m₂]; ring

end InformationTheory
