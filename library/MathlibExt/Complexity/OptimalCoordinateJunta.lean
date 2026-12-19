/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma const_on_fiber {n} {J : Finset (Fin n)} (g : BoolCube n → ℝ)
    (h : ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) {S : Finset (Fin n)} (notSub : ¬S ⊆ J) :
    boolFourierCoeff n g S = 0 := by
  obtain ⟨i,hi,hj⟩ := not_subset.mp notSub
  have fixed : (fun x => g (flipCoord x i)) = g := by
    funext x; apply h; intro t ht; exact flipCoord_apply_of_ne x fun e => hj (e ▸ ht)
  have eq := boolFourierCoeff_comp_flipCoord g i S; rw [fixed,ite_eq_left hi] at eq; linarith
private lemma fiberMean {n} (J : Finset (Fin n)) (f : BoolCube n → ℝ) (x : BoolCube n) :
    (𝔼 y : BoolCube n, f (fun i => if i ∈ J then x i else y i)) =
      ∑ S : Finset (Fin n) with S ⊆ J, boolFourierCoeff n f S * cubeChi n S x := by
  have atom (S : Finset (Fin n)) :
      (𝔼 y : BoolCube n, cubeChi n S (fun i => if i ∈ J then x i else y i)) =
        if S ⊆ J then cubeChi n S x else 0 := by
    by_cases sub : S ⊆ J
    · have eq (y : BoolCube n) : cubeChi n S (fun i => if i ∈ J then x i else y i) =
          cubeChi n S x := by
        apply prod_congr rfl; intro i hi; simp [sub hi]
      simp [eq,sub]
    · obtain ⟨i,hi,hj⟩ := not_subset.mp sub
      let z (y : BoolCube n) j := if j ∈ J then x j else y j
      have commute y : z (flipCoord y i) = flipCoord (z y) i := by
        funext j; by_cases e : j=i
        · subst j; simp [z,flipCoord,hj]
        · by_cases u : j ∈ J <;> simp [z,flipCoord,e,u]
      have eq := expect_comp_flipCoord (fun y => cubeChi n S (z y)) i
      simp only [commute,cubeChi_flipCoord,hi,ite_true,expect_neg_distrib] at eq
      rw [ite_eq_right sub]; change (𝔼 y, cubeChi n S (z y)) = 0; linarith
  conv_lhs => enter [2,y]; rw [← sum_boolFourierCoeff_mul_cubeChi f]
  rw [expect_sum_comm,sum_filter]; apply sum_congr rfl; intro S _
  rw [← mul_expect,atom]; split <;> simp

/-- **Optimal prediction from specified coordinates.**
Let $f$ be a sign function on uniform $n$-bit inputs and let $J$ be any set of observed
positions. The predictor that takes the sign of the conditional mean of $f$ given these
positions, with ties assigned $+1$, minimizes disagreement among all sign predictors using
only $J$. Its error is exactly half of one minus the mean absolute conditional mean. If $W$
is the sum of squared parity correlations on sets not contained in $J$, its error lies in
$[W/4,W/2]$. Both the empty and full observation sets are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §9.6, final step of Theorem 9.28, p. 269; §3.4, Proposition 3.31, pp.
80–81, and §3.6, Exercise 3.34, p. 89.
The source uses the upper estimate in junta approximation; the optimality formula and
matching lower estimate are the finite projection calculation stated here. -/
theorem optimal_coordinate_junta {n : ℕ} (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (J : Finset (Fin n)) :
    let m := fun x : BoolCube n => 𝔼 y : BoolCube n, f (fun i => if i ∈ J then x i else y i)
    let h := fun x => if 0 ≤ m x then (1:ℝ) else -1
    let W := ∑ S : Finset (Fin n) with ¬S ⊆ J, boolFourierCoeff n f S ^ 2
    (∀ x y, (∀ i ∈ J, x i = y i) → h x = h y) ∧
      (∀ g : BoolCube n → ℝ, (∀ x, g x = 1 ∨ g x = -1) →
        (∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) → boolDist f h ≤ boolDist f g) ∧
      2*boolDist f h = 1-(𝔼 x, |m x|) ∧ W/4 ≤ boolDist f h ∧ boolDist f h ≤ W/2 := by
  classical
  intro m h W
  have obs x y (e : ∀ i ∈ J, x i = y i) : m x = m y := by
    apply expect_congr rfl; intro z _; congr 1; funext i; by_cases t : i ∈ J <;> simp [t,e]
  have hc x y (e : ∀ i ∈ J, x i = y i) : h x = h y := by simp only [h,obs x y e]
  have hs x : h x = 1 ∨ h x = -1 := by dsimp [h]; split <;> simp
  have coeff S : boolFourierCoeff n m S = if S ⊆ J then boolFourierCoeff n f S else 0 := by
    have eq : m = fun x => ∑ T, (if T ⊆ J then boolFourierCoeff n f T else 0)*cubeChi n T x := by
      funext x; rw [show m x = _ from fiberMean J f x]; simp [sum_filter,ite_mul]
    rw [eq,boolFourierCoeff_sum_mul_cubeChi]
  have risk (g : BoolCube n → ℝ) (sg : ∀ x, g x = 1 ∨ g x = -1)
      (go : ∀ x y, (∀ i ∈ J, x i = y i) → g x = g y) :
      2*boolDist f g = 1-(𝔼 x, m x*g x) := by
    have point x : 2*(if f x ≠ g x then (1:ℝ) else 0) = 1-f x*g x := by
      rcases sign x with a|a <;> rcases sg x with b|b <;> norm_num [a,b]
    have r : (𝔼 x, f x*g x) = 𝔼 x, m x*g x := by
      simp only [expect_mul_eq_sum_boolFourierCoeff_mul,coeff]; apply sum_congr rfl; intro S _
      by_cases sub : S ⊆ J <;> simp [sub, const_on_fiber g go]
    rw [boolDist,mul_expect]; simp_rw [point]; rw [expect_sub_distrib,Fintype.expect_const,r]
  have peak x : m x*h x = |m x| := by
    by_cases e : 0 ≤ m x
    · simp [h,e,abs_of_nonneg e]
    · simp [h,e,abs_of_neg (lt_of_not_ge e)]
  have best := risk h hs hc; simp_rw [peak] at best
  refine ⟨hc,?_,best,?_⟩
  · intro g sg go; have le := expect_le_expect (s := univ) (fun x _ => show m x*g x ≤ |m x| by
      rcases sg x with e|e <;> simp [e,neg_le_abs,le_abs_self]); linarith [risk g sg go]
  · have total : ∑ S, boolFourierCoeff n f S^2 = 1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
      have eq x : f x^2=1 := by rcases sign x with e|e <;> norm_num [e]
      simp [eq]
    have energy : (𝔼 x, m x^2) + W = 1 := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [coeff]; dsimp [W]
      rw [sum_filter, ← sum_add_distrib, ← total]; apply sum_congr rfl; intro S _
      by_cases sub : S ⊆ J <;> simp [sub]
    have bounded x : |m x| ≤ 1 := by
      apply (abs_expect_le _ _).trans; apply expect_le univ_nonempty; intro y _
      rcases sign (fun i => if i ∈ J then x i else y i) with e|e <;> norm_num [e]
    have e₁ := expect_le_expect (s := univ) (fun x _ => show m x^2 ≤ |m x| by
      nlinarith [mul_nonneg (abs_nonneg (m x)) (sub_nonneg.mpr (bounded x)),sq_abs (m x)])
    have e₂ := expect_nonneg (s := univ) (fun x _ => sq_nonneg (1-|m x|))
    simp only [sub_sq,one_pow,mul_one,sq_abs,expect_add_distrib,expect_sub_distrib,
      Fintype.expect_const, ← mul_expect] at e₂
    constructor <;> linarith

end BooleanCube
