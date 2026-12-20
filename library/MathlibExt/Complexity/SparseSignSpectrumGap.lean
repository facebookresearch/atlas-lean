/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma isolatedPair {n : ℕ} (A B C : Finset (Fin n)) (a b c : ℝ)
    (ab : A ≠ B) (ac : c = 0 ∨ A ≠ C) (bc : c = 0 ∨ B ≠ C)
    (f : BoolCube n → ℝ) (unit : ∀ x, f x ^ 2 = 1)
    (form : ∀ x, f x = a * cubeChi n A x + b * cubeChi n B x + c * cubeChi n C x) : a * b = 0 := by
  let K := cubeChi n
  have ss (T : Finset (Fin n)) x : K T x ^ 2 = 1 := by simp [K,sq]
  have ortho S T : (𝔼 x, K S x * K T x) = if S = T then 1 else 0 := by
    rw [← boolFourierCoeff_eq_expect]; exact boolFourierCoeff_cubeChi S T
  have point (x : BoolCube n) : K A x * K B x =
      (a^2+b^2+c^2)*(K A x*K B x) + 2*a*b + (2*a*c)*(K B x*K C x) +
        (2*b*c)*(K A x*K C x) := by
    have term := congrArg (fun t => t*(K A x*K B x)) (unit x).symm
    rw [form] at term; dsimp only [K] at *
    linear_combination term + (a^2*cubeChi n A x*cubeChi n B x+2*a*b*(cubeChi n B x)^2+
      2*a*c*cubeChi n B x*cubeChi n C x)*(ss A x) +
      (b^2*cubeChi n A x*cubeChi n B x+2*a*b+2*b*c*cubeChi n A x*cubeChi n C x)*(ss B x) +
      c^2*cubeChi n A x*cubeChi n B x*(ss C x)
  have h := congrArg (fun g : BoolCube n → ℝ => 𝔼 x,g x) (funext point)
  simp only [expect_add_distrib, ← mul_expect,ortho,ite_eq_right ab,
    mul_zero,zero_add,Fintype.expect_const] at h
  rcases ac with rfl|hac
  · simpa using (by nlinarith only [h] : a*b=0)
  · rcases bc with rfl|hbc
    · nlinarith only [h]
    · simp only [ite_eq_right hac,ite_eq_right hbc,mul_zero,add_zero] at h; linarith

/-- **Two and three are impossible Walsh support sizes for sign-valued scores.**
On a finite cube with uniform measure, count the frequencies whose normalized real
Walsh coefficient is nonzero. If all score values are signs, neither two nor three is
a possible count. This includes dimension zero and does not require a balanced score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.21, p. 37, which asks about sign scores with exactly two or
three nonzero Fourier coefficients. The exclusion of both sizes is proved here. -/
theorem sparse_sign_spectrum_gap {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, |f x| = 1) :
    let S := univ.filter (fun T => boolFourierCoeff n f T ≠ 0)
    S.card ≠ 2 ∧ S.card ≠ 3 := by
  intro S; let c := boolFourierCoeff n f
  have hmem T : T ∈ S ↔ c T ≠ 0 := by simp [S,c]
  have form x : f x = ∑ T ∈ S,c T*cubeChi n T x := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f x]; symm
    apply sum_subset (subset_univ _); intro T _ ht
    simp only [not_congr (hmem T),not_not] at ht; simp [ht]
  have unit x : f x ^ 2 = 1 := by rw [← sq_abs,hf]; norm_num
  constructor
  · intro two; obtain ⟨A,B,hAB,hS⟩ := card_eq_two.mp two
    have z := isolatedPair A B A (c A) (c B) 0 hAB (Or.inl rfl) (Or.inl rfl) f unit
      (fun x => by rw [form,hS]; simp [hAB])
    exact (mul_ne_zero ((hmem A).mp (by simp [hS])) ((hmem B).mp (by simp [hS]))) z
  · intro three; obtain ⟨A,B,C,hAB,hAC,hBC,hS⟩ := card_eq_three.mp three
    have z := isolatedPair A B C (c A) (c B) (c C) hAB (Or.inr hAC) (Or.inr hBC) f unit
      (fun x => by rw [form,hS]; simp [hAB,hAC,hBC,add_assoc])
    exact (mul_ne_zero ((hmem A).mp (by simp [hS])) ((hmem B).mp (by simp [hS]))) z

end BooleanCube
