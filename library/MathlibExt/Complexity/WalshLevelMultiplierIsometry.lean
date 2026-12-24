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

/-- **Isometries that scale Walsh levels separately are exactly the levelwise signs.**
The inner product after two real level multipliers is the spectral sum with their product
as weight. Projections to distinct levels are orthogonal and the squared norm of one level
is its Fourier energy. A single multiplier preserves the squared norm of every real table
exactly when its scalar on every degree at most $n$ belongs to $\{-1,1\}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.18, p. 37, asks for the inner products between level
components of one cube score. The polarized formula for arbitrary tables and radial multipliers,
and the classification of multipliers that preserve every squared norm, are proved here. -/
theorem walsh_level_multiplier_isometry (n : ℕ) :
    let T := fun (a : ℕ → ℝ) (f : BoolCube n → ℝ) x =>
      ∑ S,a S.card*boolFourierCoeff n f S*cubeChi n S x
    let P := fun (k : ℕ) => T (fun j => if j=k then 1 else 0)
    (∀ a b f g, (𝔼 x,T a f x*T b g x)=
      ∑ S,(a S.card*b S.card)*(boolFourierCoeff n f S*boolFourierCoeff n g S)) ∧
      (∀ f k l, (𝔼 x,P k f x*P l f x)=if k=l then
        ∑ S : Finset (Fin n) with S.card=k, boolFourierCoeff n f S^2 else 0) ∧
      ∀ a : ℕ → ℝ, (∀ f, (𝔼 x,(T a f x)^2)=𝔼 x,f x^2) ↔ ∀ k≤n,a k=1 ∨ a k= -1 := by
  classical
  intro T P
  have cf a f S : boolFourierCoeff n (T a f) S=a S.card*boolFourierCoeff n f S :=
    boolFourierCoeff_sum_mul_cubeChi ..
  have mixed a b f g : (𝔼 x,T a f x*T b g x)=
      ∑ S,(a S.card*b S.card)*(boolFourierCoeff n f S*boolFourierCoeff n g S) := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [cf]
    apply sum_congr rfl; intro S _; ring
  refine ⟨mixed,?_,?_⟩
  · intro f k l; dsimp only [P]
    rw [mixed (fun j => if j=k then 1 else 0) (fun j => if j=l then 1 else 0) f f]
    by_cases e : k=l
    · subst l; rw [ite_eq_left rfl,sum_filter]; apply sum_congr rfl; intro S _
      by_cases h : S.card=k <;> simp [h,sq]
    · rw [ite_eq_right e]; apply sum_eq_zero; intro S _; by_cases h : S.card=k <;> simp [h,e]
  · intro a; constructor
    · intro preserve k hk
      obtain ⟨S,_,card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
        (n := k) (by simpa using hk)
      have h := preserve (cubeChi n S)
      simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,cf,boolFourierCoeff_cubeChi] at h
      simpa [ite_pow,mul_ite,card] using h
    · intro good f; simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,cf]
      apply sum_congr rfl; intro S _
      rcases good S.card (by simpa using S.card_le_univ) with h|h <;> simp [h]

end BooleanCube
