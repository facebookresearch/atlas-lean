/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Cancellation gives the exact deficits in both endpoint Walsh norm inequalities.**
For real cube data and a fixed frequency, align the data by its character. If $p,m$ are
the mean positive and negative parts of this signed table, the gap between the mean
absolute value and the coefficient magnitude is $2\min(p,m)$. At a fixed vertex the same
formula holds with sums of the two aligned spectral parts and with the gap between the
spectral one-norm and the value magnitude. Equality in either inequality means one part vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.9, p. 86, asks for the two endpoint inequalities between
spatial and spectral norms. The two signed cancellation formulas at each frequency and vertex,
and the corresponding exact deficits for absolute values, are proved here. -/
theorem walsh_endpoint_cancellation {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n))
    (x : BoolCube n) :
    let c := boolFourierCoeff n f
    let a := fun y => f y*cubeChi n S y
    let b := fun T => c T*cubeChi n T x
    let p := 𝔼 y,max (a y) 0
    let q := 𝔼 y,max (-a y) 0
    let P := ∑ T,max (b T) 0
    let Q := ∑ T,max (-b T) 0
    (𝔼 y, |f y|)-|c S|=2*min p q ∧ (∑ T,|c T|)-|f x|=2*min P Q ∧
      |c S| ≤ (𝔼 y, |f y|) ∧ |f x| ≤ ∑ T,|c T| ∧
      (|c S|=(𝔼 y, |f y|) ↔ p=0 ∨ q=0) ∧ (|f x|=(∑ T,|c T|) ↔ P=0 ∨ Q=0) := by
  classical
  intro c a b p q P Q
  have plus (z : ℝ) : max z 0 + max (-z) 0 = |z| := by
    simp only [abs,max_def]; split_ifs <;> linarith
  have minus (z : ℝ) : max z 0 - max (-z) 0 = z := by simp only [max_def]; split_ifs <;> linarith
  have A : p+q=𝔼 y,|f y| := by
    dsimp only [p,q]; rw [←expect_add_distrib]; simp_rw [plus,a,abs_mul]; apply expect_congr rfl
    intro y _; rcases cubeChi_eq_one_or_neg_one S y with e|e <;> simp [e]
  have B : P+Q=∑ T,|c T| := by
    dsimp only [P,Q]; rw [←sum_add_distrib]; simp_rw [plus,b,abs_mul]; apply sum_congr rfl
    intro T _; rcases cubeChi_eq_one_or_neg_one T x with e|e <;> simp [e]
  have A' : p-q=c S := by
    dsimp [p,q]; rw [←expect_sub_distrib]; simp_rw [minus]
    exact (boolFourierCoeff_eq_expect f S).symm
  have B' : P-Q=f x := by
    dsimp [P,Q]; rw [←sum_sub_distrib]; simp_rw [minus]
    exact sum_boolFourierCoeff_mul_cubeChi f x
  have pair (l r : ℝ) : l+r-|l-r|=2*min l r := by
    simp only [abs,max_def,min_def]; split_ifs <;> linarith
  have pn : 0 ≤ p := by
    rw [show p=(∑ y,max (a y) 0)/(2:ℝ)^n from expect_eq_sum_div_two_pow _]; positivity
  have qn : 0 ≤ q := by
    rw [show q=(∑ y,max (-a y) 0)/(2:ℝ)^n from expect_eq_sum_div_two_pow _]; positivity
  have pn' : 0 ≤ P := sum_nonneg fun _ _ => le_max_right ..
  have qn' : 0 ≤ Q := sum_nonneg fun _ _ => le_max_right ..
  have z (l r : ℝ) (hl : 0≤l) (hr : 0≤r) : (|l-r|=l+r ↔ l=0 ∨ r=0) := by
    simp only [abs,max_def]; split_ifs <;> grind
  rw [←A,←A',←B,←B']; exact ⟨pair _ _,pair _ _,by linarith [pair p q,le_min pn qn],
    by linarith [pair P Q,le_min pn' qn'],z _ _ pn qn,z _ _ pn' qn'⟩

end BooleanCube
