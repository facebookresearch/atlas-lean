/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# The absolute values of a rank-one operator and of its adjoint

On a complex Hilbert space let `T = α • rankOne ℂ ψ φ`, the operator `x ↦ α ⟪φ, x⟫ ψ`, and put
`s = ‖α‖ * ‖φ‖ * ‖ψ‖`. Then `T.adjoint * T` is `s ^ 2` times the orthogonal projection onto the
line of `φ`, and `T * T.adjoint` is `s ^ 2` times the one onto the line of `ψ`. So the absolute
values `CFC.abs T` and `CFC.abs T.adjoint`, their positive square roots, are `s` times these
projections (`InnerProductSpace.abs_smul_rankOne_and_adjoint`).

## References

- [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.
  (§4.3, Problem 4.8, p. 139)][teschl2014mathematical].
-/

open InnerProductSpace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- The case `α = 1`: for `T = rankOne ℂ x y` the right-hand side is nonnegative and its square is
-- `star T * T`, and a nonnegative operator has only one nonnegative square root.
private theorem abs_rankOne (x y : H) :
    CFC.abs (rankOne ℂ x y) = (‖x‖ * ‖y‖) • (ℂ ∙ y).starProjection := by
  have hP : IsStarProjection (ℂ ∙ y).starProjection := isStarProjection_starProjection
  refine CFC.sqrt_unique ?_ (smul_nonneg (by positivity) hP.nonneg)
  rw [smul_mul_smul_comm, hP.isIdempotentElem.eq, star_eq_adjoint, adjoint_rankOne, mul_def,
    rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K]
  ext z
  rw [_root_.smul_apply, _root_.smul_apply, rankOne_apply,
    ← Submodule.smul_starProjection_singleton ℂ z, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  push_cast
  ring

/-- **Absolute values of a rank-one operator and its adjoint.** Let $H$ be a complex Hilbert space
whose inner product is linear in the second variable, let $\alpha\in\mathbb C$ and
$\varphi,\psi\in H$, and let $T$ be the bounded operator $Tx=\alpha\langle\varphi,x\rangle\psi$ on
$H$. Write $P_v$ for the orthogonal projection of $H$ onto $\mathbb Cv$, so that $P_0=0$, and
$|B|=(B^*B)^{1/2}$ for the positive square root of $B^*B$. Then

$$|T|=s\,P_\varphi,\qquad |T^*|=s\,P_\psi,\qquad s=|\alpha|\,\|\varphi\|\,\|\psi\|.$$

If $\varphi=0$ or $\psi=0$, then $|T|=|T^*|=0$.

So taking the adjoint exchanges the two lines and keeps the scalar.

Source: posed as an exercise in [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.
(§4.3, Problem 4.8, p. 139)][teschl2014mathematical]. The answer, zero vectors included, is
formalized here. -/
public theorem InnerProductSpace.abs_smul_rankOne_and_adjoint (α : ℂ) (φ ψ : H) :
    CFC.abs (α • rankOne ℂ ψ φ) = (‖α‖ * ‖φ‖ * ‖ψ‖) • (ℂ ∙ φ).starProjection ∧
      CFC.abs (α • rankOne ℂ ψ φ).adjoint = (‖α‖ * ‖φ‖ * ‖ψ‖) • (ℂ ∙ ψ).starProjection ∧
      (φ = 0 ∨ ψ = 0 →
        CFC.abs (α • rankOne ℂ ψ φ) = 0 ∧ CFC.abs (α • rankOne ℂ ψ φ).adjoint = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CFC.abs_smul, abs_rankOne, smul_smul, mul_comm ‖ψ‖, mul_assoc]
  · rw [map_smulₛₗ, adjoint_rankOne, CFC.abs_smul, abs_rankOne, smul_smul, RCLike.norm_conj,
      mul_assoc]
  · rintro (rfl | rfl) <;> simp
