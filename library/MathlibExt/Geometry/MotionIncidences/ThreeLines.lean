/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.ProjectiveLines
import MathlibExt.RingTheory.MvPolynomial.HomogeneousLineRestriction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Quadrics through three lines

A line imposes at most three linear conditions on a quaternary quadratic form.
The expansion on a pair of vectors controls the other points of a secant.
-/

namespace MathlibExt.Geometry.MotionIncidences

attribute [local instance] finite_forms

local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "V" => Fin 4 → ℝ

private noncomputable def restrictQuadric (L : Line) : Forms 4 2 →ₗ[ℝ] Forms 2 2 :=
  ((pull (parametrization L)).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin 4) ℝ 2).subtype).codRestrict _
      fun Q => homogeneous_pull _ Q.property

/-- Any three real projective lines in projective three-space lie on a
common nonzero homogeneous quadratic form, allowing repeated lines. -/
public theorem quadric_through_three (A B M : Line) :
    ∃ Q : Poly, Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧ Contains Q A ∧ Contains Q B ∧ Contains Q M := by
  let T := (restrictQuadric A).prod ((restrictQuadric B).prod (restrictQuadric M))
  have hl : ¬Function.Injective T := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod, Module.finrank_prod, finrank_forms 3, finrank_forms 1] at h
    revert h; decide
  obtain ⟨Q, hQ, hn⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hl)
  change (restrictQuadric A Q, restrictQuadric B Q, restrictQuadric M Q) = (0, 0, 0) at hQ
  obtain ⟨ha, hbc⟩ := Prod.mk.inj hQ
  obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
  exact ⟨Q.val, Q.property, fun e => hn (Subtype.ext e),
    (contains_iff _ _).mpr (congrArg Subtype.val ha),
    (contains_iff _ _).mpr (congrArg Subtype.val hb),
    (contains_iff _ _).mpr (congrArg Subtype.val hc)⟩

/-- A real homogeneous quadratic form on four-space evaluated along
`s x + y` is determined by its values at `x`, `y` and `x + y`, by
`MvPolynomial.IsHomogeneous.exists_polynomial_eval_line`. -/
public theorem quadratic_eval {Q : Poly} (h : Q.IsHomogeneous 2) (x y : V) (s : ℝ) :
    MvPolynomial.eval (s • x + y) Q = s ^ 2 * MvPolynomial.eval x Q +
      s * (MvPolynomial.eval (x + y) Q - MvPolynomial.eval x Q - MvPolynomial.eval y Q) +
        MvPolynomial.eval y Q := by
  obtain ⟨P, hd, he, hc⟩ := h.exists_polynomial_eval_line Q 2 y x
  have hp (t : ℝ) : MvPolynomial.eval (t • x + y) Q =
      P.coeff 0 + P.coeff 1 * t + MvPolynomial.eval x Q * t ^ 2 := by
    have ht : t • x + y = fun i => y i + x i * t := by
      funext i
      simp [mul_comm, add_comm]
    rw [ht, ← he, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp [Finset.sum_range_succ, hc]
  have h₀ := hp 0
  have h₁ := hp 1
  simp only [zero_smul, zero_add, mul_zero, add_zero, one_smul, mul_one,
    one_pow, zero_pow (by decide : 2 ≠ 0)] at h₀ h₁
  rw [hp, h₁, h₀]
  ring

end MathlibExt.Geometry.MotionIncidences
