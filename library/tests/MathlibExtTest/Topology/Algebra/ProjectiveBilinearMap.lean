/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.ProjectiveBilinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-! # The two projective slices can differ, and the scalar field matters -/

noncomputable section

open Function Projectivization Complex
open scoped ComplexConjugate LinearAlgebra.Projectivization

namespace ProjectiveBilinearMapTest

-- Over ℝ the two-dimensional space ℂ has the nonsymmetric division product (z,w) ↦ conj(z) w.
private abbrev twist : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mul ℝ ℂ).comp Complex.conjAe.toLinearMap

private lemma twist_ne (z : ℂ) (hz : z ≠ 0) (w : ℂ) (hw : w ≠ 0) : twist z w ≠ 0 :=
  mul_ne_zero (by simpa using hz : conj z ≠ 0) hw

private abbrev op := bilinearMap twist.toContinuousBilinearMap twist_ne
private abbrev u := mk ℝ (1 : ℂ) one_ne_zero
private abbrev d := mk ℝ (1 + I) (by intro h; simpa using congrArg Complex.re h)

-- The slice with the left input fixed at [1] is the identity on the entire projective
-- line. The other slice is still a homeomorphism but sends [1+i] to the distinct [1-i].
example : IsHomeomorph (fun p => op (u, p)) ∧ IsHomeomorph (fun p => op (p, u)) ∧
    (∀ p, op (u, p) = p) ∧ op (d, u) ≠ d := by
  refine ⟨(isHomeomorph_bilinearMap_slices twist twist_ne u).1,
    (isHomeomorph_bilinearMap_slices twist twist_ne u).2, ?_, ?_⟩
  · intro p; induction p using ind with | h z hz =>
      rw [show op (u, mk ℝ z hz) = _ from
        bilinearMap_mk twist.toContinuousBilinearMap twist_ne 1 one_ne_zero z hz]
      congr 1; change conj (1 : ℂ) * z = z; simp
  · intro h
    rw [show op (d, u) = _ from
      bilinearMap_mk twist.toContinuousBilinearMap twist_ne _ _ 1 one_ne_zero] at h
    obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
    change r • (1 + I : ℂ) = conj (1 + I) * 1 at hr
    have hre := congrArg Complex.re hr
    have him := congrArg Complex.im hr
    simp at hre him
    linarith

-- A pencil of complex 3-by-3 matrices in two independent parameters must have a singular
-- nonzero member, regardless of what its two coefficient matrices are.
example (b : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ b x y = 0 := by
  by_contra! h
  have hd := b.finrank_eq_one_of_nonsingular (fun x hx y hy => h x y hx hy)
  simp at hd

-- The one-dimensional bound is attained over ℂ for every nonzero scalar multiple of
-- ordinary scalar multiplication, including maps on a rectangular pair of spaces.
example {n : ℕ} (a : ℂ) (ha : a ≠ 0) (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ) (hv : v ≠ 0) :
    (a • LinearMap.lsmul ℂ (Fin n → ℂ)) z v ≠ 0 := by
  change a • z • v ≠ 0; exact smul_ne_zero ha (smul_ne_zero hz hv)

end ProjectiveBilinearMapTest
