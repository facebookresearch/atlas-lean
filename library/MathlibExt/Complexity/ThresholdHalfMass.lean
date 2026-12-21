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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def lin {n : ℕ} (w : Fin n → ℝ) (x : BoolCube n) := ∑ i, w i*cubeVal (x i)
private lemma neg_lin {n} (w : Fin n → ℝ) (x : BoolCube n) :
    lin w (cubeMul x (fun _ => false)) = -lin w x := by
  have neg i : cubeVal (cubeMul x (fun _ => false) i) = -cubeVal (x i) := by
    cases h : x i <;> simp [cubeMul,h]
  simp only [lin,neg,mul_neg,sum_neg_distrib]
private lemma high {n} (w : Fin n → ℝ) (S : Finset (Fin n)) (hs : 1 < S.card) :
    boolFourierCoeff n (lin w) S=0 := by
  rw [boolFourierCoeff_eq_expect]; dsimp [lin]; simp_rw [sum_mul,expect_sum_comm]
  apply sum_eq_zero; intro i _; simp_rw [mul_assoc, ← mul_expect]
  have e : ({i} : Finset (Fin n)) ≠ S := fun h => by rw [← h] at hs; simp at hs
  rw [show (𝔼 x, cubeVal (x i)*cubeChi n S x) = boolFourierCoeff n (cubeChi n {i}) S by
    simp [boolFourierCoeff_eq_expect],boolFourierCoeff_cubeChi]; simp [e]
private lemma khin {n} (w : Fin n → ℝ) :
    (𝔼 x, (lin w x)^2) ≤ 2*(𝔼 x, |lin w x|)^2 := by
  let L := lin w; let G x := |L x|
  have singleton i : boolFourierCoeff n G {i}=0 := by
    have tr := expect_comp_cubeMul (fun x => G x*cubeChi n {i} x) (fun _ => false)
    have ge x : G (cubeMul x (fun _ => false))=G x := by simp [G,L,neg_lin]
    simp only [ge,cubeChi_cubeMul,show cubeChi n {i} (fun _ => false) = -1 by simp,
      mul_neg,mul_one,expect_neg_distrib] at tr
    rw [boolFourierCoeff_eq_expect]; linarith
  have var : 2*boolVariance G ≤ boolTotalInfluence G := by
    rw [boolVariance_eq_sum_sq,boolTotalInfluence_eq_sum_card_mul_sq,sum_filter,mul_sum]
    apply sum_le_sum; intro S _; by_cases one : S.card=1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one; simp [singleton]
    · split_ifs with h
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); exact_mod_cast show 2≤S.card by
          have := h.card_pos; omega
      · simp only [mul_zero]; positivity
  have lip : boolTotalInfluence G ≤ boolTotalInfluence L := by
    apply sum_le_sum; intro i _; apply expect_le_expect; intro x _
    dsimp [G]; rw [div_pow,div_pow]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub ..)
  have linear : boolTotalInfluence L ≤ 𝔼 x,L x^2 := by
    rw [boolTotalInfluence_eq_sum_card_mul_sq,expect_sq_eq_sum_boolFourierCoeff_sq]
    apply sum_le_sum; intro S _; by_cases h : 1 < S.card
    · simp [L,high w S h]
    · simpa using mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ 1 by exact_mod_cast le_of_not_gt h)
        (sq_nonneg (boolFourierCoeff n L S))
  rw [boolVariance_eq_expect_sq_sub_sq] at var; simp only [G,sq_abs] at var
  linarith
private lemma homogenize {n} (w : Fin n → ℝ) (b : ℝ) (φ : ℝ → ℝ) (even : ∀ t, φ (-t) = φ t) :
    (𝔼 y, φ (lin (Fin.cons b w) y)) = 𝔼 x, φ (b+lin w x) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have row (a : Bool) (x : BoolCube n) : lin (Fin.cons b w) (e (a,x)) = b*cubeVal a+lin w x := by
    simp [lin,Fin.sum_univ_succ,e,Fin.consEquiv_apply]
  rw [← Fintype.expect_equiv e (fun p => φ (lin (Fin.cons b w) (e p))) _ (fun _ => rfl),
    ← univ_product_univ,expect_product]; simp_rw [row]
  have tr := expect_comp_cubeMul (fun x => φ (-b+lin w x)) (fun _ => false)
  simp only [neg_lin, ← neg_add,even] at tr
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]; simp [tr.symm]

/-- **An affine threshold retains at least half its Fourier mass through level one.**
Let $f$ be a sign-valued function on $n$ uniform bits. Suppose there are real weights and
an offset such that the resulting affine score has strictly positive product with $f$ at
every input. Then the squared mean plus the sum of squared singleton Fourier coefficients
is at least $1/2$. No balance assumption on the threshold or its output is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 5.2 and its proof, pp. 114–115; Exercise 2.55. -/
theorem threshold_half_mass {n : ℕ} (f : BoolCube n → ℝ) (w : Fin n → ℝ) (b : ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (sep : ∀ x, 0 < f x * (b + ∑ i, w i * cubeVal (x i))) :
    (1/2:ℝ) ≤ ∑ S : Finset (Fin n) with S.card ≤ 1, boolFourierCoeff n f S^2 := by
  classical
  let L x := b+lin w x
  have k := khin (Fin.cons b w)
  rw [homogenize w b (fun t => t^2) (by intro; ring),homogenize w b abs abs_neg] at k
  have rep x : |L x|=f x*L x := by
    have s : 0 < f x*L x := sep x
    rcases sign x with a|a <;> rw [a] at s ⊢
    · simp only [one_mul] at s ⊢; exact abs_of_pos s
    · simp only [neg_one_mul] at s ⊢; exact abs_of_neg (by linarith)
  have nonzero : 0 < 𝔼 x,L x^2 := by
    apply expect_pos _ univ_nonempty; intro x _
    have h : L x ≠ 0 := fun z => by
      have := sep x; change 0 < f x*L x at this; simp [z] at this
    exact sq_pos_of_ne_zero h
  let F := univ.filter fun S : Finset (Fin n) => S.card ≤ 1
  have off S (h : S ∉ F) : boolFourierCoeff n L S=0 := by
    have gt : 1 < S.card := by simpa [F] using h
    have ne : S ≠ ∅ := by intro e; simp [e] at gt
    dsimp [L]; rw [boolFourierCoeff_add,boolFourierCoeff_const,high w S gt]; simp [ne]
  have restrict (h : Finset (Fin n) → ℝ) (hz : ∀ S ∉ F, h S=0) : ∑ S ∈ F,h S = ∑ S,h S :=
    sum_subset (subset_univ F) fun S _ out => hz S out
  have cs := sum_mul_sq_le_sq_mul_sq F (boolFourierCoeff n f) (boolFourierCoeff n L)
  rw [restrict _ (fun S h => by simp [off S h]),
    restrict (fun S => boolFourierCoeff n L S^2) (fun S h => by simp [off S h]),
    ← expect_mul_eq_sum_boolFourierCoeff_mul, ← expect_sq_eq_sum_boolFourierCoeff_sq] at cs
  change (𝔼 x,L x^2) ≤ 2*(𝔼 x,|L x|)^2 at k; simp_rw [rep] at k
  change 1/2 ≤ ∑ S ∈ F, _
  apply le_of_mul_le_mul_right _ nonzero; linarith only [k,cs]

end BooleanCube
