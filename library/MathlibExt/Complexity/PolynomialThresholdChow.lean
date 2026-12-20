/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma sum_eq_each {n} (u v : BoolCube n → ℝ) (leq : ∀ x, u x ≤ v x)
    (eq : (𝔼 x, u x) = 𝔼 x, v x) (x : BoolCube n) : u x = v x := by
  by_contra ne
  have lt := sum_lt_sum (fun y _ => leq y) ⟨x, mem_univ x, (leq x).lt_of_ne ne⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card] at eq
  have nc : (Fintype.card (BoolCube n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact lt.ne ((div_left_inj₀ nc).mp eq)

/-- **Chow parameters for polynomial thresholds.** Let $f$ be the sign of a polynomial of
degree at most $k$ on the Boolean cube, taking sign $+1$ at zero. If a sign-valued function
$g$ agrees with $f$ on the Fourier coefficients indexed by all sets of size at most $k$,
then $g=f$ everywhere. The comparison function need not itself be a threshold function.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §5.1, Theorem 5.8, p. 116 (and the sign convention on p. 113). -/
theorem eq_of_chow_parameters {n k : ℕ} (p g : BoolCube n → ℝ) (deg : MultilinearDegreeLE n p k)
    (hg : ∀ x, g x = 1 ∨ g x = -1) :
    let f := fun x => if 0 ≤ p x then (1 : ℝ) else -1
    (∀ S : Finset (Fin n), S.card ≤ k → boolFourierCoeff n g S = boolFourierCoeff n f S) →
      g = f := by
  intro f h
  have e : (𝔼 x, g x * p x) = 𝔼 x, f x * p x := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul,expect_mul_eq_sum_boolFourierCoeff_mul]
    apply sum_congr rfl; intro S _
    by_cases low : S.card ≤ k
    · rw [h S low]
    · simp [deg S (lt_of_not_ge low)]
  have leq x : g x * p x ≤ f x * p x := by
    rcases hg x with q|q <;> dsimp [f] <;> split <;> rw [q] <;> linarith
  have le x : g x ≤ f x := by
    have same := sum_eq_each _ _ leq e x
    by_cases neg : p x < 0
    · exact le_of_eq (mul_right_cancel₀ (ne_of_lt neg) same)
    · rcases hg x with eq|eq <;> simp [eq,f,le_of_not_gt neg]
  funext x; apply sum_eq_each _ _ le _ x
  rw [expect_eq_boolFourierCoeff_empty,expect_eq_boolFourierCoeff_empty,h ∅ (by simp)]

end BooleanCube
