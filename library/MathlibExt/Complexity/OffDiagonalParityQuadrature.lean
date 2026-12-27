/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Bool

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff
private lemma chiProd {n} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x*cubeChi n T x = cubeChi n (S∆T) x := by
  have form A : cubeChi n A x=∏ i,if i∈A then cubeVal (x i) else 1 := by
    rw [← prod_filter]; simp [cubeChi]
  simp only [form, ← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases s : i∈S <;> by_cases t : i∈T <;> simp [mem_symmDiff,s,t]

/-- **Only off-diagonal parity pairs cost error in a small-bias second moment.**
Let a finite $n$-bit sampling law assign nonnegative weights summing to one, with every
nonempty parity mean of magnitude at most $0\le e\le1$. For any expansion in distinct
parities with real coefficients $a_S$, let $Q$ be the sampled mean square and
$E=\sum_S a_S^2$. Then $|Q-E|\le e((\sum_S |a_S|)^2-E)$.
For every nonnegative coefficient vector, some sampling law of this kind attains the bound,
with $Q-E=e((\sum_S |a_S|)^2-E)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Corollary 6.39, p. 157, gives the second-moment estimate with bound
$\varepsilon\|\hat f\|_1^2$. Exercise 6.32(a), p. 168, states the sharpened bound
$\varepsilon(\|\hat f\|_1^2-\|f\|_2^2)$; the notes on p. 171 (not read; unverified) attribute
Exercise 6.32 to Ben-Sasson, Sudan, Vadhan and Wigderson. The book does not state the
attainment clause. -/
theorem off_diagonal_parity_quadrature (n : ℕ) (a : Finset (Fin n) → ℝ) (e : ℝ)
    (he : 0 ≤ e) (le : e ≤ 1) :
    let score := fun x => ∑ S,a S*cubeChi n S x
    let E := ∑ S,a S^2
    let loss := e*((∑ S,|a S|)^2-E)
    let adm := fun w : BoolCube n → ℝ => (∀ x,0≤w x) ∧ (∑ x,w x)=1 ∧
      ∀ J : Finset (Fin n), J.Nonempty → |∑ x,w x*cubeChi n J x|≤e
    (∀ w,adm w → |(∑ x,w x*score x^2)-E|≤loss) ∧
      ((∀ S,0≤a S) → ∃ w,adm w ∧ (∑ x,w x*score x^2)-E=loss) := by
  classical
  intro f E loss adm
  have expand (w : BoolCube n → ℝ) : (∑ x,w x*f x^2) =
      ∑ S,∑ T,(a S*a T)*(∑ x,w x*cubeChi n (S∆T) x) := by
    dsimp only [f]; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro S _; rw [sum_comm]
    apply sum_congr rfl; intro T _; apply sum_congr rfl; intro x _; rw [← chiProd]; ring
  have diag S : ∑ T : Finset (Fin n), (if S=T then a S*a T else 0)=a S^2 := by simp [sq]
  constructor
  · rintro w ⟨_,mass,bias⟩; let K S T := ∑ x,w x*cubeChi n (S∆T) x
    have err S T : |a S*a T*K S T-(if S=T then a S*a T else 0)| ≤
        e*(|a S| * |a T| - (if S=T then |a S| * |a T| else 0)) := by
      by_cases h : S=T
      · simp [h,K,mass]
      · have H := bias (S∆T) (nonempty_iff_ne_empty.mpr (by simpa using h))
        simpa [h,abs_mul,K,mul_comm e] using
          mul_le_mul_of_nonneg_left H (mul_nonneg (abs_nonneg (a S)) (abs_nonneg (a T)))
    have de : (∑ x,w x*f x^2)-E = ∑ S,∑ T,(a S*a T*K S T-if S=T then a S*a T else 0) := by
      rw [expand]; simp only [sum_sub_distrib,diag,E,K]
    rw [de]; calc _ ≤ ∑ S,∑ T,|a S*a T*K S T-if S=T then a S*a T else 0| :=
                        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S _ => abs_sum_le_sum_abs ..)
                  _ ≤ _ := (sum_le_sum (s := univ) fun S _ =>
                    sum_le_sum (s := univ) fun T _ => err S T).trans_eq (by
                    simp only [← mul_sum,sum_sub_distrib]; simp [loss,E, ← sum_mul,sq])
  · intro positive; let z : BoolCube n := fun _ => true
    let w (x : BoolCube n) := (1-e)/(2:ℝ)^n + (if x=z then e else 0)
    have avg (g : BoolCube n → ℝ) : (∑ x,w x*g x) = (1-e)*(𝔼 x,g x)+e*g z := by
      simp only [w,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
        ← mul_sum,
        expect_eq_sum_div_two_pow]; ring
    have cz J : cubeChi n J z=1 := by simp [z,cubeChi]
    refine ⟨w,⟨fun x => add_nonneg (div_nonneg (by linarith) (by positivity))
      (by split <;> positivity),?_,?_⟩,?_⟩
    · simpa [Fintype.expect_const] using avg (fun _ => 1)
    · intro J nn; rw [avg,cz,expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]
      simp [nn.ne_empty,abs_of_nonneg he]
    · have uni : (𝔼 x,f x^2)=E := by
        rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp only [f,boolFourierCoeff_sum_mul_cubeChi,E]
      rw [avg,uni]; simp [f,cz,loss,abs_of_nonneg (positive _)]; ring

end BooleanCube
