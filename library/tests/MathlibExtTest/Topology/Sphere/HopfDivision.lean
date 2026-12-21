/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.HopfDivision
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Tests for Hopf's commutative division algebra theorem -/

open Function Complex
open scoped ComplexConjugate Quaternion

-- Twisting multiplication on the complex plane by a minus sign changes its unit to −1.
-- The classification must preserve this particular unit and product, not just the vector space.
example : ∃ e : ℂ ≃ₗ[ℝ] ℂ, e 1 = -1 ∧ ∀ z w, e (z * w) = -(e z * e w) := by
  let b := -(LinearMap.mul ℝ ℂ)
  have hb (z w : ℂ) : b z w = -(z * w) := rfl
  rcases b.exists_real_or_complex_equiv_of_symmetric_division
      (fun z w => by simp [hb, mul_comm]) (fun z w h => by simpa [hb] using h)
      (-1) (fun z => by simp [hb]) with ⟨e, _⟩ | h
  · have h := e.finrank_eq
    simp [Complex.finrank_real_complex] at h
  · exact h

-- Hatcher's nonunital example z ⋆ w = conj(z w) is symmetric and has no zero divisors; neither
-- associativity nor an identity follows from the hypotheses of the dimension bound.
example :
    ∃ b : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ, (∀ z w, b z w = b w z) ∧
      (∀ z w, b z w = 0 → z = 0 ∨ w = 0) ∧ (¬ ∃ u, ∀ z, b u z = z) ∧
      b (b I 1) 1 ≠ b I (b 1 1) := by
  let b := (LinearMap.mul ℝ ℂ).compr₂ Complex.conjAe.toLinearMap
  have hb (z w : ℂ) : b z w = conj (z * w) := rfl
  refine ⟨b, fun z w => by rw [hb, hb, mul_comm], fun z w h => ?_, ?_, ?_⟩
  · simpa [hb] using h
  · rintro ⟨u, hu⟩
    have h1 := hu 1
    have hI := hu I
    rw [hb, mul_one] at h1
    norm_num [hb, h1, Complex.ext_iff] at hI
  · norm_num [hb, Complex.ext_iff]

-- Symmetric bilinear multiplication on a real three-space always has nonzero zero divisors.
example (b : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hs : ∀ x y, b x y = b y x) : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ b x y = 0 := by
  by_contra! h
  have hz (x y : Fin 3 → ℝ) (e : b x y = 0) : x = 0 ∨ y = 0 := by
    by_contra! hn
    exact h x y hn.1 hn.2 e
  have hdim := b.finrank_le_two_of_symmetric_division hs hz
  simp at hdim

-- Quaternion multiplication has no zero divisors in real dimension four. Dropping symmetry
-- really would lose the bound; it cannot hold for all products in this division algebra.
example : ¬ ∀ x y : ℍ[ℝ], x * y = y * x := by
  intro hs
  have h := (LinearMap.mul ℝ ℍ[ℝ]).finrank_le_two_of_symmetric_division hs
    (fun x y => mul_eq_zero.mp)
  rw [Quaternion.finrank_eq_four] at h
  omega

-- On S¹ the even squaring map does have exactly antipodal fibers.
example : ∃ f : C(Circle, Circle), (∀ x, f (-x) = f x) ∧
    ∀ x y, f x = f y ↔ x = y ∨ x = -y := by
  let f : C(Circle, Circle) := ⟨fun z => z * z, continuous_id.mul continuous_id⟩
  refine ⟨f, fun x => Subtype.ext (by change -(x : ℂ) * -x = x * x; ring), fun x y => ?_⟩
  constructor
  · intro h
    have he : (x : ℂ) * x = (y : ℂ) * y := congrArg Subtype.val h
    exact (mul_self_eq_mul_self_iff.mp he).imp Subtype.ext (fun e => Subtype.ext e)
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (by change -(y : ℂ) * -y = y * y; ring)
