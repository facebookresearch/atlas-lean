/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.NormalSpectralMatching
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace MathlibExtTest.Analysis.Matrix.NormalSpectralMatching

private abbrev a : Fin 3 → ℂ := ![Complex.I, Complex.I, -Complex.I]
private abbrev b : Fin 3 → ℂ := ![-Complex.I, Complex.I, Complex.I]

-- Different enumerations of the same nonreal spectrum. There are two copies of i, and no
-- admissible matching is the identity because the first entries disagree.
example : ∃ σ : Equiv.Perm (Fin 3), σ ≠ 1 ∧ ∀ i, a i = b (σ i) := by
  let A := diagonal a
  have hA : IsStarNormal A := by
    constructor
    change star (diagonal a) * diagonal a = diagonal a * star (diagonal a)
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.star_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · simp [Matrix.star_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm h]
  have ha : univ.val.map a = A.charpoly.roots := by
    rw [show A = diagonal a from rfl, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hb : univ.val.map b = A.charpoly.roots := by
    rw [← ha, Fin.univ_val_map, Fin.univ_val_map]
    simp [List.ofFn_succ, a, b]
    exact List.perm_append_comm (l₁ := [-Complex.I]) (l₂ := [Complex.I, Complex.I])
  obtain ⟨σ, hσ⟩ := A.hoffman_wielandt_normal A hA hA a b ha hb
  have hz : ∑ i, ‖a i - b (σ i)‖ ^ 2 = 0 := le_antisymm (by simpa using hσ)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have he (i) : a i = b (σ i) := by
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (‖a j - b (σ j)‖))).mp hz
      i (mem_univ i)
    exact sub_eq_zero.mp (by simpa using hi)
  refine ⟨σ, ?_, he⟩
  rintro rfl
  have h := congrArg Complex.im (he 0)
  norm_num [a, b] at h

-- For two arbitrary two-by-two normal matrices the result chooses between the straight and
-- crossed assignments; the inputs need not share eigenvectors or an ordering of their spectra.
example (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (x y : Fin 2 → ℂ) (hx : univ.val.map x = A.charpoly.roots)
    (hy : univ.val.map y = B.charpoly.roots) :
    ‖x 0 - y 0‖ ^ 2 + ‖x 1 - y 1‖ ^ 2 ≤ ‖A - B‖ ^ 2 ∨
      ‖x 0 - y 1‖ ^ 2 + ‖x 1 - y 0‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨σ, hσ⟩ := A.hoffman_wielandt_normal B hA hB x y hx hy
  rw [Fin.sum_univ_two] at hσ
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases two (σ 0) with h | h <;> rcases two (σ 1) with h' | h' <;> simp_all

end MathlibExtTest.Analysis.Matrix.NormalSpectralMatching
