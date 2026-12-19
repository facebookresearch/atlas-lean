/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainMultiplication

/-!
# Naturality in ideal degree of filtered cochain multiplication

Inclusions of finer ideal powers into coarser ones commute with coefficient
multiplication. The same square holds on the coefficient cochain complexes
in every pair of cochain degrees, using the cup maps and the sum of the
two ideal-degree inequalities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts
open scoped TensorProduct

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The ideal-degree restrictions preserve coefficient multiplication. -/
theorem coefficientRestriction_product {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    powerMultiplication k G α I hI a' b' ≫
        coefficientRestriction k G α I hI (Nat.add_le_add ha hb) =
      (coefficientRestriction k G α I hI ha ⊗ₘ coefficientRestriction k G α I hI hb) ≫
        powerMultiplication k G α I hI a b := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro x y
  apply Subtype.ext
  rfl

/-- The filtered cochain pairing is natural in both ideal-degree restrictions. -/
theorem cochainRestriction_pairing {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (p q : ℕ) :
    (powerPairing k G α I hI a' b').pair p q ≫
        (cochainRestriction k G α I hI (Nat.add_le_add ha hb)).f (p + q) =
      ((cochainRestriction k G α I hI ha).f p ⊗ₘ
        (cochainRestriction k G α I hI hb).f q) ≫
        (powerPairing k G α I hI a b).pair p q := by
  simpa only [powerPairing, cochainRestriction] using
    contractedCochainPairing_naturality k G (powerMultiplication k G α I hI a' b')
      (powerMultiplication k G α I hI a b) (coefficientRestriction k G α I hI ha)
      (coefficientRestriction k G α I hI hb)
      (coefficientRestriction k G α I hI (Nat.add_le_add ha hb))
      (coefficientRestriction_product k G α I hI ha hb) p q

end groupCohomology.IdealPowerFiltration
