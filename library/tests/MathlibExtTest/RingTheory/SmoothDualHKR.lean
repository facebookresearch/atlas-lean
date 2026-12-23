/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DualHochschildForms
import Mathlib.RingTheory.Smooth.Basic

/-!
# Tests for the normalized dual HKR comparison

For commutative algebras over a characteristic-zero field, the degree-zero and degree-one tests
check bijectivity without smoothness. The degree-two tests check the inverse-factorial coefficient
on a pure tensor over any field and instantiate the smooth theorem for `ℚ[X, Y]`.
-/

noncomputable section

open MathlibExt.RingTheory.DualHochschildForms
open scoped TensorProduct

universe u

variable (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]

example : ∃ h : ∀ ψ : Forms k A 0 →ₗ[k] k,
    hkrCochain k A 0 ψ ∈ TauCeti.hochschildCocycles k A k 0,
    Function.Bijective (hkrOnCohomology k A 0 h) :=
  ⟨hkrCochain_mem_cocycles k A 0, hkrOnCohomology_injective k A 0,
    hkrOnCohomology_surjective_zero k A⟩

example : ∃ h : ∀ ψ : Forms k A 1 →ₗ[k] k,
    hkrCochain k A 1 ψ ∈ TauCeti.hochschildCocycles k A k 1,
    Function.Bijective (hkrOnCohomology k A 1 h) :=
  ⟨hkrCochain_mem_cocycles k A 1, hkrOnCohomology_injective k A 1,
    hkrOnCohomology_surjective_one k A⟩

omit [CharZero k] in
example (a : Fin 3 → A) : tensorToForms k A 2 (PiTensorProduct.tprod k a) =
    (2 : k)⁻¹ • (a 0 • exteriorPower.ιMulti A 2
      (fun i ↦ KaehlerDifferential.D k A (a i.succ))) := by
  simp [tensorToForms, Nat.factorial]

example : ∃ h : ∀ ψ : Forms ℚ (MvPolynomial (Fin 2) ℚ) 2 →ₗ[ℚ] ℚ,
    hkrCochain ℚ (MvPolynomial (Fin 2) ℚ) 2 ψ ∈
      TauCeti.hochschildCocycles ℚ (MvPolynomial (Fin 2) ℚ) ℚ 2,
    Function.Bijective (hkrOnCohomology ℚ (MvPolynomial (Fin 2) ℚ) 2 h) :=
  WantedExt.AlgebraicGeometry.DualHochschildFormsWanted.smooth_dual_hkr ℚ (MvPolynomial (Fin 2) ℚ) 2
