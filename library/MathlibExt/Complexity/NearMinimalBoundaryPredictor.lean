/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Almost minimal total influence gives a one-bit predictor.**
Let a sign-valued test on $n>0$ fair bits have mean zero and total influence at most
$1+\delta$, where $\delta\ge0$. Then some coordinate, possibly with its sign reversed,
disagrees with the test on at most a $\delta/(1+\delta)$ fraction of inputs. In particular
a balanced test of total influence one agrees with a signed coordinate everywhere.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.35, p. 138, which asks for dictator approximation from nearly
minimal total influence at volume one half and suggests error at most δ. The explicit finite
estimate in the stated form and its proof are given here. -/
theorem near_minimal_boundary_predictor {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (mean : (𝔼 x, f x) = 0) (δ : ℝ) (non : 0 ≤ δ)
    (hI : boolTotalInfluence f ≤ 1 + δ) :
    ∃ i : Fin n, ∃ b : Bool, (𝔼 x, if f x=cubeVal b*cubeVal (x i) then (0:ℝ) else 1) ≤ δ/(1+δ) := by
  classical
  let c := boolFourierCoeff n f; let w S := c S^2
  have c0 : c ∅=0 := (expect_eq_boolFourierCoeff_empty f).symm.trans mean
  have mass : (∑ S,w S)=1 := by
    change (∑ S,boolFourierCoeff n f S^2)=1; rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have eq x : f x^2=1 := by rcases hf x with h|h <;> rw [h] <;> norm_num
    simp_rw [eq]; exact Fintype.expect_const _
  have level : (∑ S with S.card=1,w S)=∑ i : Fin n,w {i} := by
    rw [univ_filter_card_eq,powersetCard_one,sum_map]; rfl
  have per S : (2:ℝ)*w S ≤ (if S.card=1 then w S else 0)+(S.card:ℝ)*w S := by
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; simp [w,c0]
    by_cases one : S.card=1
    · simp [one]; ring_nf; exact le_rfl
    · have large : (2:ℝ)≤S.card := by exact_mod_cast (by have := h.card_pos; omega : 2≤S.card)
      simp only [ite_eq_right one,zero_add]; exact mul_le_mul_of_nonneg_right large (sq_nonneg _)
  have low := sum_le_sum (s := univ) fun S _ => per S
  rw [← mul_sum,mass,sum_add_distrib, ← sum_filter,level] at low
  have coeff i : |c {i}|≤boolInfluence f i := by
    let d x := (f x-f (flipCoord x i))/2
    have eq := boolFourierCoeff_derivative f i {i}
    simp only [mem_singleton_self,ite_true,boolFourierCoeff_eq_expect,cubeChi_singleton] at eq
    have absP x : |d x*cubeVal (x i)|=(d x)^2 := by
      dsimp only [d]; rw [abs_mul,abs_cubeVal,mul_one]
      rcases hf x with h|h <;> rcases hf (flipCoord x i) with e|e <;> rw [h,e] <;> norm_num
    have cmp := abs_sum_le_sum_abs (fun x => d x*cubeVal (x i)) univ
    change |boolFourierCoeff n f {i}|≤𝔼 x,(d x)^2
    simp only [boolFourierCoeff_eq_expect,cubeChi_singleton]
    rw [← eq,expect_eq_sum_div_two_pow,expect_eq_sum_div_two_pow,
      abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^n)]
    apply div_le_div_of_nonneg_right _ (by positivity); simpa only [absP] using cmp
  obtain ⟨i,_,maxi⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => |c {i}|)
    ⟨⟨0,hn⟩,mem_univ _⟩
  let m := |c {i}|
  have upper := sum_le_sum (s := univ) fun (j : Fin n) _ =>
    calc w {j} = |c {j}| * |c {j}| := by simp [w, ← sq]
         _ ≤ m*boolInfluence f j := mul_le_mul (maxi j (mem_univ j)) (coeff j)
           (abs_nonneg _) (abs_nonneg _)
  rw [← mul_sum] at upper; change _≤m*boolTotalInfluence f at upper
  have L : 2≤(∑ j : Fin n,w {j})+boolTotalInfluence f := by
    rw [boolTotalInfluence_eq_sum_card_mul_sq]; simpa only [mul_one] using low
  have prod : 1-δ≤m*(1+δ) := by
    linarith only [L,upper,hI,mul_le_mul_of_nonneg_left hI (abs_nonneg (c {i}))]
  let b := decide (0≤c {i})
  have sign : cubeVal b*c {i}=m := by
    by_cases h : 0≤c {i}
    · simp [b,m,h,abs_of_nonneg h]
    · simp [b,m,h,abs_of_neg (lt_of_not_ge h)]
  refine ⟨i,b,?_⟩
  have mis x : (if f x=cubeVal b*cubeVal (x i) then (0:ℝ) else 1)=
      (1-cubeVal b*(f x*cubeVal (x i)))/2 := by
    rcases hf x with h|h <;> cases b <;> cases v : x i <;> norm_num [h,v]
  simp_rw [mis]; rw [← expect_div,expect_sub_distrib,Fintype.expect_const, ← mul_expect]
  have cf : (𝔼 x,f x*cubeVal (x i))=c {i} := by simp [c,boolFourierCoeff_eq_expect]
  rw [cf,sign]; apply (le_div_iff₀ (by linarith)).mpr; nlinarith only [prod]

end BooleanCube
