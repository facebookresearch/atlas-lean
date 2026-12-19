/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Algebraic independence under a left-invertible linear substitution

Let `x (i, k)` be algebraically independent over `ℚ` in `ℝ`. If a rational matrix `z : υ × κ` has
a right inverse `w` (`z * w = 1`), then the elements `y (i, j) = ∑ k, z j k * x (i, k)` are again
algebraically independent over `ℚ`.

The substitution `X (i, j) ↦ ∑ k, z j k • X (i, k)` of polynomial rings has the left inverse
given by `w`, so it is injective, and `aeval y` factors through it and the injective `aeval x`.

## Main results

* `AlgebraicIndependent.sum_ratCast_mul`: the substituted family is algebraically independent.
-/

@[expose] public section

namespace AlgebraicIndependent

/-- If `x : ι × κ → ℝ` is algebraically independent over `ℚ` and `z : υ → κ → ℚ` has a right
inverse `w` (`∑ k, z i k * w k j = if i = j then 1 else 0`), then
`(i, j) ↦ ∑ k, z j k * x (i, k)` is algebraically independent over `ℚ`. -/
theorem sum_ratCast_mul {ι κ υ : Type*} [Fintype κ] [Finite υ] [DecidableEq υ]
    (x : ι × κ → ℝ) (z : υ → κ → ℚ) (w : κ → υ → ℚ) (hx : AlgebraicIndependent ℚ x)
    (hzw : ∀ i j, ∑ k, z i k * w k j = if i = j then 1 else 0) :
    AlgebraicIndependent ℚ (fun p : ι × υ => ∑ k, (z p.2 k : ℝ) * x (p.1, k)) := by
  have := Fintype.ofFinite υ
  let y : ι × υ → ℝ := fun p => ∑ k, (z p.2 k : ℝ) * x (p.1, k)
  let f : ι × υ → MvPolynomial (ι × κ) ℚ := fun p =>
    ∑ k, MvPolynomial.C (z p.2 k) * MvPolynomial.X (p.1, k)
  let g : ι × κ → MvPolynomial (ι × υ) ℚ := fun p =>
    ∑ j, MvPolynomial.C (w p.2 j) * MvPolynomial.X (p.1, j)
  let F : MvPolynomial (ι × υ) ℚ →ₐ[ℚ] MvPolynomial (ι × κ) ℚ :=
    MvPolynomial.aeval f
  let G : MvPolynomial (ι × κ) ℚ →ₐ[ℚ] MvPolynomial (ι × υ) ℚ :=
    MvPolynomial.aeval g
  have hGF : G.comp F = AlgHom.id ℚ (MvPolynomial (ι × υ) ℚ) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    simp only [AlgHom.comp_apply, F, G, f, g, MvPolynomial.aeval_X,
      map_sum, map_mul, MvPolynomial.aeval_C, AlgHom.id_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc]
    change ∑ a, ∑ b, MvPolynomial.C (z j b) * MvPolynomial.C (w b a) *
      MvPolynomial.X (i, a) = _
    simp_rw [← MvPolynomial.C_mul]
    simp_rw [← Finset.sum_mul]
    simp_rw [← map_sum]
    simp_rw [hzw]
    simp
  have hF : Function.Injective F := by
    intro a b hab
    have hab' : (G.comp F) a = (G.comp F) b := congrArg G hab
    rwa [hGF] at hab'
  have hy : y = fun p => MvPolynomial.aeval x (f p) := by
    funext p
    simp [y, f]
  have hae : MvPolynomial.aeval y = (MvPolynomial.aeval x).comp F := by
    ext p
    simp [F, hy]
  rw [show (fun p : ι × υ => ∑ k, (z p.2 k : ℝ) * x (p.1, k)) = y from rfl]
  rw [AlgebraicIndependent, hae]
  exact (show Function.Injective (MvPolynomial.aeval x) from hx).comp hF

end AlgebraicIndependent
