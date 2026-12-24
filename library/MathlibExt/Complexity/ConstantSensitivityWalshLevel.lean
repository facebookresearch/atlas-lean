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

/-- **Pointwise sensitivity is constant exactly for a single-level sign spectrum.**
For a sign table and integer $k\ge0$, the mean square of sensitivity minus $k$ is the
sum of squared Walsh coefficients weighted by $(|S|-k)^2$. It bounds the entire Fourier
energy outside degree $k$. In particular all sensitivities are $k$ exactly when every
coefficient off degree $k$ vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.37, p. 51, gives the cube Laplacian’s sensitivity and
Fourier formulas. Exercise 2.20, p. 62 (not read; unverified), states
$\mathbb{E}[\mathrm{sens}_f(x)]=\mathbb{E}_{S\sim\mathscr{S}_f}[|S|]$ and asks to show
$\mathbb{E}[\mathrm{sens}_f(x)^2]=\mathbb{E}_{S\sim\mathscr{S}_f}[|S|^2]$; expanding
$(\mathrm{sens}_f(x)-k)^2$ with these two moments gives the identity for each $k$, and the
off-level bound and the equivalence follow from it. -/
theorem constant_sensitivity_walsh_level {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (k : ℕ) :
    let s := fun x => (univ.filter fun i => f (flipCoord x i)≠f x).card
    let c := boolFourierCoeff n f
    let D := 𝔼 x, ((s x:ℝ)-k)^2
    D=(∑ S,((S.card:ℝ)-k)^2*c S^2) ∧ (∑ S with S.card≠k,c S^2) ≤ D ∧
      ((∀ x,s x=k) ↔ ∀ S,S.card ≠ k → c S=0) := by
  classical
  intro s c D
  let L := fun x => ∑ i,(f x-f (flipCoord x i))/2
  have val x : L x=f x*s x := by
    have e i : (f x-f (flipCoord x i))/2=f x*(if f (flipCoord x i)≠f x then 1 else 0) := by
      rcases hf x with h|h <;> rcases hf (flipCoord x i) with a|a <;> norm_num [h,a]
    dsimp only [L]; simp_rw [e,←mul_sum,sum_boole]; rfl
  have spec S : boolFourierCoeff n L S=S.card*c S := by
    dsimp only [L]; simp_rw [boolFourierCoeff_eq_sum_div_two_pow,sum_mul]; rw [sum_comm, sum_div]
    have e i : (∑ x,(f x-f (flipCoord x i))/2*cubeChi n S x)/(2:ℝ)^n=
        if i∈S then c S else 0 := by
      rw [←boolFourierCoeff_eq_sum_div_two_pow]; exact boolFourierCoeff_derivative ..
    simp_rw [e]; simp [c,sum_ite_mem]
  have point x : ((s x:ℝ)-k)^2=(L x-(k:ℝ)*f x)^2 := by
    rw [val]; rcases hf x with h|h <;> rw [h] <;> ring
  have iden : D=(∑ S,((S.card:ℝ)-k)^2*c S^2) := by
    dsimp only [D]; simp_rw [point]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]
    apply sum_congr rfl; intro S _
    rw [boolFourierCoeff_sub,boolFourierCoeff_const_mul,spec]; ring
  refine ⟨iden,?_,?_⟩
  · rw [iden,sum_filter]; apply sum_le_sum; intro S _; by_cases eq : S.card=k
    · simp [eq]
    · have lb : 1 ≤ ((S.card:ℝ)-k)^2 := by
        rcases lt_or_gt_of_ne eq with lo|lo
        · have gap : (S.card:ℝ)+1 ≤ k := by exact_mod_cast lo
          have h1 : 0 ≤ (k:ℝ)-S.card-1 := by linarith
          have h2 : 0 ≤ (k:ℝ)-S.card+1 := by linarith
          nlinarith only [mul_nonneg h1 h2]
        · have gap : (k:ℝ)+1 ≤ S.card := by exact_mod_cast lo
          have h1 : 0 ≤ (S.card:ℝ)-k-1 := by linarith
          have h2 : 0 ≤ (S.card:ℝ)-k+1 := by linarith
          nlinarith only [mul_nonneg h1 h2]
      simpa [eq] using mul_le_mul_of_nonneg_right lb (sq_nonneg (c S))
  · have z : D=0 ↔ ∀ x,s x=k := by
      dsimp only [D]; rw [expect_eq_sum_div_two_pow,div_eq_zero_iff]
      simp only [pow_ne_zero n (two_ne_zero : (2:ℝ)≠0),or_false]
      rw [sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]; simp [sub_eq_zero]
    rw [←z,iden,sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    constructor
    · intro h S ne; have nn : (S.card:ℝ)≠(k:ℝ) := by exact_mod_cast ne
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h S (mem_univ _))).resolve_left
        (pow_ne_zero _ (sub_ne_zero.mpr nn)))
    · intro h S _; by_cases ne : S.card=k
      · simp [ne]
      · simp [h S ne]

end BooleanCube
