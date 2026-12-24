/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A single-coordinate refresh walk separates from uniform exactly until its last coupon.**
For independent coordinate draws with probabilities $p_i$, refresh the chosen bits fairly.
After $t$ draws the least row density relative to uniform is the chance that every bit has
been refreshed. The antipodal output attains it. Inclusion–exclusion evaluates the cover
probability as $\sum_S(-1)^{|S|}(1-\sum_{i\in S}p_i)^t$, also for zero selection weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, defines averages over uniform completions with a
fixed set of observed coordinates. For independently chosen single-site refreshes with a
prescribed distribution, the minimum row density, its exact alternating-sum cover probability
and the antipodal witness are proved here; the coupon collection result is not attributed to the
exercise. -/
theorem cube_refresh_separation_cover (n t : ℕ) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) (x : BoolCube n) :
    let seen := fun w : Fin t → Fin n => univ.image w
    let prob := fun w : Fin t → Fin n => ∏ j,p (w j)
    let cover := ∑ w : Fin t → Fin n,if seen w=univ then prob w else 0
    let K := fun y : BoolCube n => ∑ w : Fin t → Fin n,prob w*
      (if ∀ i,i∉seen w → y i=x i then (2:ℝ)^(n-(seen w).card) else 0)
    (𝔼 y,K y)=1 ∧ cover=(∑ S : Finset (Fin n),(-1:ℝ)^S.card*(1-(∑ i∈S,p i))^t) ∧
      IsLeast (Set.range K) cover ∧ K (fun i => !(x i))=cover := by
  classical
  intro seen prob cover K
  have law : (∑ w,prob w)=1 := by
    dsimp only [prob]; rw [←Fintype.prod_sum (fun (_ : Fin t) i => p i)]; simp [unit]
  have norm (A : Finset (Fin n)) :
      (𝔼 y : BoolCube n, if ∀ i,i∉A → y i=x i then (2:ℝ)^(n-A.card) else 0)=1 := by
    let b := fun (i : Fin n) (z : Bool) => if i∈A then (1:ℝ) else if z=x i then 2 else 0
    have val (y : BoolCube n) : (∏ i,b i (y i))=
        if ∀ i,i∉A → y i=x i then (2:ℝ)^(n-A.card) else 0 := by
      split_ifs with good
      · have e i : b i (y i)=if i∈Aᶜ then 2 else 1 := by by_cases h : i∈A <;> simp [b,h,good i]
        simp_rw [e]; rw [Fintype.prod_ite_mem,prod_const,card_compl]; simp
      · push Not at good; obtain ⟨i,hi,miss⟩ := good
        exact prod_eq_zero (mem_univ i) (by simp [b,hi,miss])
    simp_rw [←val,Fintype.expect_eq_sum_div_card,←Fintype.prod_sum]
    have row i : (∑ z,b i z)=2 := by
      by_cases hi : i∈A <;> cases h : x i <;> norm_num [b,hi,h,Fintype.sum_bool]
    simp_rw [row]; simp
  have antip : K (fun i => !(x i))=cover := by
    apply sum_congr rfl; intro w _; by_cases all : seen w=univ
    · simp [all]
    · have miss : ¬∀ i,i∉seen w → (!(x i))=x i := by
        intro h; apply all; apply eq_univ_of_forall; intro i
        by_contra m; have := h i m; cases x i <;> simp_all
      simp only [ite_eq_right all,ite_eq_right miss,mul_zero]
  have min y : cover≤K y := by
    apply sum_le_sum; intro w _; by_cases h : seen w=univ
    · simp [h]
    · simp only [ite_eq_right h]; apply mul_nonneg (prod_nonneg fun _ _ => hp _)
      split_ifs <;> positivity
  have avoid S : (∑ w : Fin t → Fin n,if Disjoint S (seen w) then prob w else 0)=
      (1-(∑ i∈S,p i))^t := by
    have val w : (∏ j,if w j∈S then 0 else p (w j))=if Disjoint S (seen w) then prob w else 0 := by
      by_cases d : Disjoint S (seen w)
      · rw [ite_eq_left d]; dsimp only [prob]; apply prod_congr rfl; intro j _
        exact ite_eq_right (fun h => disjoint_left.mp d h (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
      · obtain ⟨i,hs,hi⟩ := not_disjoint_iff.mp d; obtain ⟨j,_,eq⟩ := mem_image.mp hi
        rw [ite_eq_right d]; exact prod_eq_zero (mem_univ j) (ite_eq_left (eq ▸ hs))
    simp_rw [←val]; rw [←Fintype.prod_sum (fun (_ : Fin t) i => if i∈S then 0 else p i)]
    have sum : (∑ i,if i∈S then 0 else p i)=1-∑ i∈S,p i := by
      have e := sum_add_sum_compl S p; rw [unit] at e
      have eq i : (if i∈S then 0 else p i)=if i∈Sᶜ then p i else 0 := by
        by_cases h : i∈S <;> simp [h]
      simp_rw [eq]; rw [←sum_filter]; simp only [filter_mem_eq_inter,univ_inter]; linarith only [e]
    simp [sum]
  have alt (A : Finset (Fin n)) :
      (∑ S : Finset (Fin n),if Disjoint S A then (-1:ℝ)^S.card else 0)=if A=univ then 1 else 0 := by
    have eq : univ.filter (fun S : Finset (Fin n) => Disjoint S A)=Aᶜ.powerset := by
      ext; simp only [mem_filter,mem_univ,true_and,mem_powerset]
      exact disjoint_left.trans (by simp [subset_iff])
    rw [←sum_filter,eq]; have z := sum_powerset_neg_one_pow_card (x := Aᶜ)
    by_cases h : A=univ
    · subst A; simp
    · have ne : Aᶜ≠∅ := by simpa using h
      rw [ite_eq_right h]; rw [ite_eq_right ne] at z; exact_mod_cast z
  refine ⟨?_,?_,⟨⟨_,antip⟩,fun y ⟨z,eq⟩ => eq ▸ min z⟩,antip⟩
  · dsimp only [K]; simp_rw [expect_sum_comm,←mul_expect,norm,mul_one,law]
  · simp_rw [←avoid,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro w _
    have e S : (-1:ℝ)^S.card*(if Disjoint S (seen w) then prob w else 0)=
        (if Disjoint S (seen w) then (-1:ℝ)^S.card else 0)*prob w := by split_ifs <;> ring
    simp_rw [e,←sum_mul,alt]; split_ifs <;> simp

end BooleanCube
