/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Canonical free coordinates after scalar extension. -/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Free coordinates under scalar extension

For commutative rings k and R with R a k-algebra, scalar extension identifies R ⊗[k] (I →₀ k)
with the free R-module I →₀ R for any index type I. The R-linear equivalence sends a pure
tensor r ⊗ v to the function whose i-th value is algebraMap k R (v i) * r.

Its inverse sends single i r to r ⊗ single i 1. In particular, the extended unit-coordinate
basis maps to the unit-coordinate basis over R. The rings and index type may have different
carrier universes.

See Bourbaki, *Algebra*, Chapter III, for extension of scalars.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w

namespace Finsupp

variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]
  (I : Type w)

open scoped Classical

/-- The coordinate formula for `TensorProduct.finsuppScalarRight_apply_tmul_apply`,
with the scalar action written as multiplication by the image under `algebraMap`. -/
theorem scalarExtensionCoordinates_tmul_apply (r : R) (v : I →₀ k) (i : I) :
    TensorProduct.finsuppScalarRight k R R I (r ⊗ₜ[k] v) i = algebraMap k R (v i) * r := by
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply, Algebra.smul_def]

/-- The single-coordinate form of `TensorProduct.finsuppScalarRight_apply_tmul_apply`:
the image is supported at `i`, with coefficient `algebraMap k R c * r`. -/
theorem scalarExtensionCoordinates_tmul_single (r : R) (i : I) (c : k) :
    TensorProduct.finsuppScalarRight k R R I (r ⊗ₜ[k] single i c) =
      single i (algebraMap k R c * r) := by
  classical
  ext j
  rw [scalarExtensionCoordinates_tmul_apply]
  by_cases h : i = j
  · subst j
    simp only [single_eq_same]
  · have hji : j ≠ i := Ne.symm h
    rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji, map_zero, zero_mul]

/-- The unit-coordinate case of `scalarExtensionCoordinates_tmul_single`:
`TensorProduct.finsuppScalarRight` sends each extended basis vector to its counterpart over `R`. -/
theorem scalarExtensionCoordinates_basis (i : I) :
    TensorProduct.finsuppScalarRight k R R I
      ((1 : R) ⊗ₜ[k] single i (1 : k)) = single i (1 : R) := by
  rw [scalarExtensionCoordinates_tmul_single, map_one, one_mul]

end Finsupp
