/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering edge and wedge weights from biased cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32; §3.5.4, variance, pp. 68–69. Vadhan analyzes random cuts and
finite second moments. The biased cut covariance classes and inverse measurements are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BiasedCutWedgeReadout
open Finset

/-- **Covariance contribution of two independently vertex-colored cut edges.**
Here $p$ is the common probability of the first color; the integer records the number of
shared endpoints of two simple undirected edges. Two, one and zero correspond to identical,
incident and disjoint edges. The event tested is that an edge has opposite endpoint colors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32; §3.5.4, variance, pp. 68–69. Vadhan analyzes a uniformly random
cut. The three biased covariance contributions are computed here. -/
def cov (p : ℝ) (s : ℕ) :=
  let q := 2*p*(1-p)
  if s=2 then q*(1-q) else if s=1 then p*(1-p)*(1-2*p)^2 else 0

/-- **Two cut variances determine edge squares and ordered incident products.**
For a simple weighted graph with finitely many edges, suppose joint cut-event masses
have the independent-color
values: one crossing on a repeated edge, both outer endpoints opposite the shared color
on a wedge, and independent crossings on disjoint edges. The variance of the sum is the
sum of the weighted covariances. Its values at biases one half and one quarter determine
the two inventories, hence predict the variance at every common bias. The wedge inventory
counts both orders, not the two orientations of each individual edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32; §3.5.4, variance, pp. 68–69. Vadhan treats random cuts and finite
variance. The two-bias inverse for weighted edge and wedge inventories is proved here. -/
theorem inverse {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) (meet : E → E → Prop)
    [DecidableRel meet] (noLoop : ∀ e,¬meet e e) :
    let side := fun p : ℝ ↦ 2*p*(1-p)
    let joint := fun p e f ↦ if e=f then side p else if meet e f then
      p*(1-p)^2+(1-p)*p^2 else side p*side p
    let V := fun p ↦ (∑ e,∑ f,w e*w f*joint p e f)-(∑ e,w e*side p)^2
    let A := ∑ e,w e^2; let B := ∑ e,∑ f,if meet e f then w e*w f else 0
    (∀ p e f,joint p e f-(side p)^2=cov p (if e=f then 2 else if meet e f then 1 else 0)) ∧
      (∀ p,V p=cov p 2*A+cov p 1*B) ∧ A=4*V (1/2) ∧ B=(64*V (1/4)-15*A)/3 := by
  classical
  intro side joint V A B
  have event p e f : joint p e f-(side p)^2=
      cov p (if e=f then 2 else if meet e f then 1 else 0) := by
    dsimp [joint,side,cov]; by_cases eq : e=f <;> by_cases ne : meet e f <;> simp [eq,ne] <;> ring
  have form p : V p=cov p 2*A+cov p 1*B := by
    have square : (∑ e,w e*side p)^2=∑ e,∑ f,w e*w f*(side p)^2 := by
      rw [pow_two,sum_mul]; apply sum_congr rfl; intro e _; rw [mul_sum]
      apply sum_congr rfl; intro f _; ring
    dsimp only [V,A,B]; rw [square,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro e _; rw [← sum_sub_distrib,mul_sum]
    have diag : cov p 2*w e^2=∑ f,if f=e then cov p 2*w f^2 else 0 := by simp
    rw [diag]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro f _
    have h := event p e f; by_cases eq : e=f
    · subst f; simp [noLoop] at h ⊢; linear_combination w e*w e*h
    · by_cases ne : meet e f
      · simp [eq,Ne.symm eq,ne] at h ⊢; linear_combination w e*w f*h
      · simp [eq,Ne.symm eq,ne,cov] at h ⊢; linear_combination w e*w f*h
  refine ⟨event,form,?_,?_⟩
  · rw [form]; norm_num [cov]; ring
  · rw [form]; norm_num [cov]; ring

end MathlibExt.Combinatorics.BiasedCutWedgeReadout
