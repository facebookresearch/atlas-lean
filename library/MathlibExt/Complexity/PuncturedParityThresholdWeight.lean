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

-- The witness in the proof is full parity on $k+1$ bits with its value changed at the
-- all-positive input, and the score is that function minus its top Walsh component.
/-- **A strict degree-$k$ threshold with little low-degree Fourier weight.**
For every $k\ge0$ there are a function $f$ on $\{-1,1\}^{k+1}$ taking only the values $1$
and $-1$, and a real function $g$ on the same cube of multilinear degree at most $k$, such that
$f(x)g(x)>0$ for every $x$, and the sum of the squared Fourier coefficients
$\hat f(S)^2$ over all $S$ with $|S|\le k$ equals $1-(1-2^{-k})^2$, which is strictly less than
$2^{1-k}$.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.11, p. 135, which asks, for each k≥1, for a degree-k
polynomial threshold function with Fourier weight below 2^(1−k) through level k.
C. Gotsman and N. Linial, *Spectral properties of threshold functions*, Combinatorica 14(1)
(1994), 35–50, Lemma 3.1, p. 41, and the remark after Theorem 3.3, p. 42, for changing one
value of parity and taking the function without its top coefficient as the separating score
(not read; unverified). The exact value $1-(1-2^{-k})^2$ and the case $k=0$ are proved
here. -/
theorem punctured_parity_threshold_weight (k : ℕ) :
    ∃ f g : BoolCube (k+1) → ℝ, (∀ x, f x=1 ∨ f x= -1) ∧ MultilinearDegreeLE (k+1) g k ∧
      (∀ x, 0<f x*g x) ∧
      (∑ S : Finset (Fin (k+1)) with S.card≤k, boolFourierCoeff (k+1) f S^2)=
        1-(1-1/(2:ℝ)^k)^2 ∧ 1-(1-1/(2:ℝ)^k)^2<2/(2:ℝ)^k := by
  classical
  let z : BoolCube (k+1) := fun _ => true
  let χ := cubeChi (k+1) (univ : Finset (Fin (k+1)))
  let f x := χ x-2*(if x=z then (1:ℝ) else 0)
  let t := 1-1/(2:ℝ)^k
  let g x := f x-t*χ x
  have zval : χ z=1 := by simp [χ,z,cubeChi]
  have bits x : f x=1 ∨ f x= -1 := by
    by_cases e : x=z
    · subst x; norm_num [f,zval]
    · simpa [f,e,χ] using cubeChi_eq_one_or_neg_one (n := k+1) univ x
  have atTop : boolFourierCoeff (k+1) f univ=t := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]
    have e x : f x*cubeChi (k+1) univ x=1-(if x=z then 2 else 0) := by
      by_cases h : x=z
      · subst x; change f z*χ z=_; simp [f,zval]
      · simp [f,χ,h,cubeChi_mul_self]
    simp_rw [e,sum_sub_distrib]; simp [t,pow_succ]; field_simp
  have deg : MultilinearDegreeLE (k+1) g k := by
    intro S hs; have e : S=univ := by
      apply eq_of_subset_of_card_le (subset_univ _); simp; omega
    subst S; dsimp only [g]; rw [boolFourierCoeff_sub,boolFourierCoeff_const_mul,atTop]
    simp [χ]
  have pos : 0<1/(2:ℝ)^k := by positivity
  have one : 1/(2:ℝ)^k≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have strict x : 0<f x*g x := by
    by_cases e : x=z
    · subst x; dsimp only [g,f]; rw [ite_eq_left rfl,zval]; dsimp [t]; linarith
    · have val : f x=χ x := by simp [f,e]
      dsimp only [g]; rw [val]; dsimp [t]
      rcases cubeChi_eq_one_or_neg_one (n := k+1) univ x with h|h <;>
        change χ x=_ at h <;> rw [h] <;> linarith
  have total := expect_sq_eq_sum_boolFourierCoeff_sq f
  have sq x : f x^2=1 := by rcases bits x with h|h <;> norm_num [h]
  simp_rw [sq,Fintype.expect_const] at total
  have eq : (univ.filter fun S : Finset (Fin (k+1)) => S.card≤k)=univ.erase univ := by
    ext S; simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]; constructor
    · intro h e; subst S; simp at h
    · intro h; have := card_lt_card (ssubset_of_subset_of_ne (subset_univ S) h); simpa using this
  refine ⟨f,g,bits,deg,strict,?_,?_⟩
  · rw [eq]; have h := sum_erase_add (univ : Finset (Finset (Fin (k+1))))
      (fun S => boolFourierCoeff (k+1) f S^2) (mem_univ univ)
    rw [atTop,← total] at h; linarith only [h]
  · rw [show 2/(2:ℝ)^k=2*(1/2^k) by ring]; nlinarith only [sq_pos_of_pos pos]

end BooleanCube
