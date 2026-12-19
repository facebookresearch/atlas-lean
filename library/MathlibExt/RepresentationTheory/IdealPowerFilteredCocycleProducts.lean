/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerFilteredCocycleLifts
public import MathlibExt.RepresentationTheory.IdealPowerCochainMultiplication

/-!
# Products of filtered cocycle lifts

The signed cochain pairing restricts to the cycle objects. Applying it
to the coefficientwise filtered lifts of two ambient cocycles gives a cocycle
in the sum ideal degree and sum cochain degree. Its underlying cochain is exactly
the filtered cup pairing of the two lifted cochains.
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

/-- The cycle product of the ideal-power coefficient pairing. -/
def filteredCycleProduct (a b p q : ℕ)
    (x : (powerCochains k G α I hI a).cycles p)
    (y : (powerCochains k G α I hI b).cycles q) :
    (powerCochains k G α I hI (a + b)).cycles (p + q) :=
  ((powerPairing k G α I hI a b).pairCycles p q).hom (x ⊗ₜ[k] y)

/-- The cycle-product inclusion is the filtered cochain pairing of the two
 cycle inclusions. -/
theorem filteredCycleProduct_i (a b p q : ℕ)
    (x : (powerCochains k G α I hI a).cycles p)
    (y : (powerCochains k G α I hI b).cycles q) :
    ((powerCochains k G α I hI (a + b)).iCycles (p + q)).hom
        (filteredCycleProduct k G α I hI a b p q x y) =
      ((powerPairing k G α I hI a b).pair p q).hom
        ((((powerCochains k G α I hI a).iCycles p).hom x) ⊗ₜ[k]
          (((powerCochains k G α I hI b).iCycles q).hom y)) := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ[k] y))
    ((powerPairing k G α I hI a b).pairCycles_i p q)
  exact h

/-- The product of two filtered lifts of ambient cocycles. -/
def filteredLiftProduct (a b p q : ℕ)
    (z : (algebraCochains k G α).X p) (w : (algebraCochains k G α).X q)
    (hz : ∀ g : Fin p → G, z g ∈ I ^ a) (hw : ∀ g : Fin q → G, w g ∈ I ^ b)
    (hdz : ((algebraCochains k G α).d p (p + 1)).hom z = 0)
    (hdw : ((algebraCochains k G α).d q (q + 1)).hom w = 0) :
    (powerCochains k G α I hI (a + b)).cycles (p + q) :=
  filteredCycleProduct k G α I hI a b p q
    (filteredCocycleLift k G α I hI a p z hz hdz)
    (filteredCocycleLift k G α I hI b q w hw hdw)

/-- The product of the filtered cocycle lifts has the filtered cup
 product cochain, with no alternative representative. -/
theorem filteredLiftProduct_i (a b p q : ℕ)
    (z : (algebraCochains k G α).X p) (w : (algebraCochains k G α).X q)
    (hz : ∀ g : Fin p → G, z g ∈ I ^ a) (hw : ∀ g : Fin q → G, w g ∈ I ^ b)
    (hdz : ((algebraCochains k G α).d p (p + 1)).hom z = 0)
    (hdw : ((algebraCochains k G α).d q (q + 1)).hom w = 0) :
    ((powerCochains k G α I hI (a + b)).iCycles (p + q)).hom
        (filteredLiftProduct k G α I hI a b p q z w hz hw hdz hdw) =
      ((powerPairing k G α I hI a b).pair p q).hom
        (filteredCochainLift k G α I hI a p z hz ⊗ₜ[k]
          filteredCochainLift k G α I hI b q w hw) := by
  rw [filteredLiftProduct, filteredCycleProduct_i,
    filteredCocycleLift_i, filteredCocycleLift_i]

end groupCohomology.IdealPowerFiltration
