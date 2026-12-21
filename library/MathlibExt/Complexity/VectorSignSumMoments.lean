/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma energy {n : ℕ} (g : BoolCube n → ℝ) :
    boolTotalInfluence g = 𝔼 x, g x * (∑ i,(g x-g (flipCoord x i))/2) := by
  have E i : boolInfluence g i=𝔼 x,g x*((g x-g (flipCoord x i))/2) := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul,boolInfluence_eq_sum_sq,sum_filter]
    apply sum_congr rfl; intro S _; rw [boolFourierCoeff_derivative]; split_ifs <;> ring
  simp only [boolTotalInfluence,E,mul_sum,expect_sum_comm]

/-- **The norm of a vector sign sum has a sharp second-moment bound.**
Let $g$ be the norm of a signed sum of $n$ vectors in a real normed space, with independent
uniform bit signs. At every word the sum of the half-differences between $g$ and its one-bit
neighbors is at most $g$. Consequently $2\operatorname{Var}(g)\le\mathbb E[g^2]$ and
$\mathbb E[g^2]\le2(\mathbb E[g])^2$. The factor two is attained with positive mean by two
equal vectors on the real line.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.55(a–c), p. 66, which asks for a pointwise generator bound
and the sharp first-to-second moment comparison for the norm of a vector sign sum. The proof and
explicit two-vector witness are given here. -/
theorem vector_sign_sum_moments {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (w : Fin n → V) :
    let g := fun x : BoolCube n => ‖∑ i, cubeVal (x i) • w i‖
    (∀ x, (∑ i, (g x - g (flipCoord x i)) / 2) ≤ g x) ∧
      2 * boolVariance g ≤ (𝔼 x, g x ^ 2) ∧ (𝔼 x, g x ^ 2) ≤ 2 * (𝔼 x, g x) ^ 2 ∧
      (let h := fun x : BoolCube 2 => ‖(∑ i,cubeVal (x i) • (1:ℝ))‖
       0 < (𝔼 x,h x) ∧ (𝔼 x,h x^2)=2*(𝔼 x,h x)^2) := by
  intro g
  let v (x : BoolCube n) (i : Fin n) := cubeVal (x i) • w i
  let s x := ∑ i, v x i
  have flip (x : BoolCube n) i : s (flipCoord x i)=s x-(2:ℝ) • v x i := by
    have diff : s x-s (flipCoord x i)=(2:ℝ) • v x i := by
      dsimp only [s]; rw [← sum_sub_distrib,sum_eq_single i]
      · simp [v,two_smul,sub_neg_eq_add]
      · intro j _ ne; simp [v,flipCoord_apply_of_ne _ ne]
      · simp
    rw [← diff]; abel
  have lap (x : BoolCube n) : (∑ i,(g x-g (flipCoord x i))/2)≤g x := by
    have sumV : (∑ i,s (flipCoord x i))=((n:ℝ)-2) • s x := by
      simp_rw [flip]; rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin, ← smul_sum,
        sub_smul,Nat.cast_smul_eq_nsmul]
    have h := norm_sum_le univ (fun i => s (flipCoord x i))
    rw [sumV,norm_smul,Real.norm_eq_abs] at h
    change (∑ i,(‖s x‖-‖s (flipCoord x i)‖)/2)≤‖s x‖
    rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [h,mul_le_mul_of_nonneg_right (le_abs_self ((n:ℝ)-2)) (norm_nonneg (s x))]
  let e : BoolCube n ≃ BoolCube n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := by intro; funext; simp
      right_inv := by intro; funext; simp }
  have even x : g (e x)=g x := by simp [g,e,neg_smul,sum_neg_distrib]
  have zero i : boolFourierCoeff n g {i}=0 := by
    rw [boolFourierCoeff_eq_expect]; simp only [cubeChi_singleton]
    let t x := g x*cubeVal (x i)
    have ht x : t (e x)= -t x := by simp [t,even,show (e x) i= !(x i) from rfl]
    have h := Fintype.expect_equiv e (fun x => -t x) t (fun x => (ht x).symm)
    rw [expect_neg_distrib] at h; change (𝔼 x,t x)=0; linarith
  have low : 2*boolVariance g ≤ boolTotalInfluence g := by
    rw [boolVariance_eq_sum_sq,boolTotalInfluence_eq_sum_card_mul_sq,sum_filter,mul_sum]
    apply sum_le_sum; intro S _; by_cases ne : S.Nonempty
    · simp only [ne,ite_true]; by_cases one : S.card=1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp one; simp [zero]
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (by have := ne.card_pos; omega : 2≤S.card)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have up := expect_le_expect (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (lap x) (show 0≤g x from norm_nonneg (s x))
  rw [← energy] at up; simp_rw [← sq] at up
  have var := low.trans up; refine ⟨lap,var,?_,?_⟩
  · rw [boolVariance_eq_expect_sq_sub_sq] at var; linarith
  · let h := fun x : BoolCube 2 => ‖(∑ i,cubeVal (x i) • (1:ℝ))‖
    have av (f : BoolCube 2 → ℝ) : (𝔼 x,f x)=(∑ a : Bool, ∑ b : Bool,f ![a,b])/4 := by
      rw [expect_eq_sum_div_two_pow]; norm_num
      rw [← (finTwoArrowEquiv Bool).symm.sum_comp f,Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]; rfl
    change 0<(𝔼 x,h x) ∧ (𝔼 x,h x^2)=2*(𝔼 x,h x)^2
    rw [av,av]; norm_num [Fintype.sum_bool,h,Fin.sum_univ_two,Real.norm_eq_abs]

end BooleanCube
