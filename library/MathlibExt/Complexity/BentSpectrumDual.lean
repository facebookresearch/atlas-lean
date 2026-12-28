/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open BooleanCube Finset Real
open scoped BigOperators

/-- **A bent sign table and its scaled Fourier spectrum are dual to each other.**
On $n$ bits identify an input with its subset of negative coordinates. For a sign table
$f$ suppose every normalized Walsh coefficient has absolute value $1/\sqrt{2^n}$. Then
$d(S)=\sqrt{2^n}\,\widehat f(S)$ takes sign values. Its coefficient at $T$ is
$f(T)/\sqrt{2^n}$, so $d$ is itself bent and a second scaled transform recovers $f$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.17, p. 165, which asks for bentness of the scaled spectrum of
a bent function. The formula for the coefficients of $d$ and the involution are derived here. -/
theorem bent_spectrum_dual (n : ℕ) (f : Finset (Fin n) → ℝ) (sign : ∀ x, |f x| = 1) :
    let E := (univ : Finset (Fin n))
    let c := sqrt ((2 : ℝ)^n)
    let d := fun S => c * fourierCoeff E f S
    (∀ S, |fourierCoeff E f S| = c⁻¹) →
      (∀ S, d S = 1 ∨ d S = -1) ∧ (∀ T, fourierCoeff E d T = f T / c) ∧
      (∀ T, |fourierCoeff E d T| = c⁻¹) ∧ (∀ T, c * fourierCoeff E d T = f T) := by
  intro E c d flat
  have cp : 0<c := sqrt_pos.2 (by positivity); have csq : c^2=(2:ℝ)^n := sq_sqrt (by positivity)
  have forward T : fourierCoeff E d T=f T/c := by
    have inv := fourier_inversion E f T (by simp [E])
    have same S : fourierChar T S=fourierChar S T := by simp [fourierChar,inter_comm]
    unfold fourierCoeff; dsimp only [d]; simp_rw [same, mul_assoc, ← mul_sum]
    rw [← inv]; simp only [E,card_univ,Fintype.card_fin, ← csq]; field_simp
  refine ⟨?_,forward,?_,?_⟩
  · intro S
    have h : |d S|=1 := by
      dsimp only [d]; rw [abs_mul,abs_of_pos cp,flat,mul_inv_cancel₀ cp.ne']
    exact (abs_eq (by norm_num : (0:ℝ)≤1)).mp h
  · intro T; rw [forward,abs_div,sign,abs_of_pos cp,one_div]
  · intro T; rw [forward]; field_simp

end MathlibExt.Complexity
