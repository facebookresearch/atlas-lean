/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Basic

/-!
# Minkowski pairing in celestial coordinates

Restricted Lorentz transformations preserve the time product minus the spatial dot product.

## i. Overview

The event coordinates put time in the first summand. Physlib's Minkowski matrix has
signature `(+---)`, so its bilinear form separates into one temporal and three spatial terms.

## ii. Key results

- `lorentz_pairing` expresses preservation of this form for any two events.

## iii. Table of contents

- A. The time and space components

## iv. References

- `Physlib.Relativity.LorentzGroup.Basic` for the matrix identity
  `LorentzGroup.transpose_mul_minkowskiMatrix_mul_self`.
-/

namespace LorentzGroup.CelestialSphere

open Matrix

/-! ## A. The time and space components -/

private lemma pairing_components (x y : Event) :
    x ⬝ᵥ (minkowskiMatrix *ᵥ y) = x (.inl 0) * y (.inl 0) -
      (fun i => x (.inr i)) ⬝ᵥ (fun i => y (.inr i)) := by
  rw [minkowskiMatrix.as_diagonal]
  simp [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, sub_eq_add_neg]

/-- For any two events, applying a restricted Lorentz transformation to both preserves
their Minkowski pairing, written as the time product minus the spatial dot product. -/
public lemma lorentz_pairing (L : restricted 3) (x y : Event) :
    let u := L.1.1 *ᵥ x
    let v := L.1.1 *ᵥ y
    u (.inl 0) * v (.inl 0) - (fun i => u (.inr i)) ⬝ᵥ (fun i => v (.inr i)) =
      x (.inl 0) * y (.inl 0) - (fun i => x (.inr i)) ⬝ᵥ (fun i => y (.inr i)) := by
  dsimp only
  rw [← pairing_components, ← pairing_components]
  calc
    _ = x ⬝ᵥ (L.1.1ᵀ *ᵥ (minkowskiMatrix *ᵥ (L.1.1 *ᵥ y))) := by
      rw [dotProduct_mulVec x, vecMul_transpose]
    _ = _ := by rw [mulVec_mulVec, mulVec_mulVec, transpose_mul_minkowskiMatrix_mul_self]

end LorentzGroup.CelestialSphere
