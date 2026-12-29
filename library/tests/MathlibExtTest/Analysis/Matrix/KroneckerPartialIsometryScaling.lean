/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.KroneckerPartialIsometryScaling
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for reciprocal scaling of Kronecker factors

The scalar factors need not themselves be partial isometries. Two distinct positive
singular values in one factor rule out every nonzero partner, while a zero factor works
regardless of the other matrix.
-/

open scoped Kronecker

namespace Matrix.KroneckerScaling.Examples

private abbrev scalar (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := of fun _ _ ↦ z

private lemma scalar_iff (z : ℂ) : (scalar z).IsPartialIsometry ↔ z * star z * z = z := by
  constructor
  · intro h
    have e := congrArg (fun T : Matrix (Fin 1) (Fin 1) ℂ ↦ T 0 0) h
    simpa [scalar, Matrix.mul_apply, conjTranspose_apply] using e
  · intro h; apply Matrix.ext; intro i j
    simpa [scalar, Matrix.mul_apply, conjTranspose_apply] using h

example : (scalar 2 ⊗ₖ scalar (1 / 2)).IsPartialIsometry ∧
    ¬(scalar 2).IsPartialIsometry ∧ ¬(scalar (1 / 2)).IsPartialIsometry := by
  refine ⟨(kronecker_iff _ _).mpr (Or.inr (Or.inr ⟨1 / 2, by norm_num, ?_, ?_⟩)), ?_, ?_⟩
  · change (scalar (((1 / 2 : ℝ) : ℂ) * 2)).IsPartialIsometry; rw [scalar_iff]; norm_num
  · change (scalar (((1 / 2 : ℝ) : ℂ)⁻¹ * (1 / 2))).IsPartialIsometry; rw [scalar_iff]; norm_num
  · rw [scalar_iff]; norm_num
  · rw [scalar_iff]; norm_num

example : scalar 2 ⊗ₖ scalar (1 / 2) = 1 := by
  ext i j; have e : i = j := Subsingleton.elim _ _; subst j
  change (2 : ℂ) * (1 / 2) = (1 : Matrix _ _ ℂ) i i; simp

private def D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]

private lemma cannot_scale (t : ℝ) (ht : 0 < t) : ¬((t : ℂ) • D).IsPartialIsometry := by
  intro h
  have e0 := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ (T 0 0).re) h
  have e1 := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ (T 1 1).re) h
  norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, conjTranspose_apply,
    diagonal_apply, Complex.mul_re, Complex.mul_im] at e0 e1
  nlinarith

example {p q : Type*} [Fintype p] [Fintype q] (B : Matrix p q ℂ) (hb : B ≠ 0) :
    D.rank = 2 ∧ ¬(D ⊗ₖ B).IsPartialIsometry := by
  have hd : D ≠ 0 := by
    intro e; have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) e
    norm_num [D] at eq
  constructor
  · have nz (i : Fin 2) : (![1, 2] : Fin 2 → ℂ) i ≠ 0 := by fin_cases i <;> norm_num
    rw [D, rank_diagonal]; simp [Fintype.card_subtype, nz]
  · intro h; rcases (kronecker_iff D B).mp h with a | b | ⟨t, pos, a, _⟩
    · exact hd a
    · exact hb b
    · exact cannot_scale t pos a

example {p q : Type*} [Fintype p] [Fintype q] (B : Matrix p q ℂ) :
    ((0 : Matrix (Fin 2) (Fin 1) ℂ) ⊗ₖ B).IsPartialIsometry :=
  (kronecker_iff _ B).mpr (Or.inl rfl)

end Matrix.KroneckerScaling.Examples
