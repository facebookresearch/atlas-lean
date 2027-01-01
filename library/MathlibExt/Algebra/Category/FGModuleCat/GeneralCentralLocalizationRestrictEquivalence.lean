/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationLift
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Localization of actual localized-ring modules

An actual module over the original central localization ring is restricted
through the original ring map. Its original linear unit into native Ore
localization is bijective. The actual universal lift of its identity is
an equivalence over the localized ring, with that original unit as inverse.

The native fraction formula and both whole round trips retain these actual
maps. The original module carrier lies in its independent universe; its
native localization lies in the maximum of ring and module universes.
These are module prerequisites for Weibel, II.Application 6.4.1, printed page 120.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

/-- An actual localized-ring module keeps every element under its original restricted unit. -/
theorem generalCentralLocalizationRestrictedUnit_injective :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    Function.Injective (generalCentralLocalizationUnit S (M := N)) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x y h
  have hh := congrArg (generalCentralLocalizationLift S (LinearMap.id : N →ₗ[R] N)) h
  simpa only [generalCentralLocalizationLift_unit, LinearMap.id_apply] using hh

/-- The actual inverse denominator lifts every fraction to an original restricted unit value. -/
theorem generalCentralLocalizationRestrictedUnit_surjective :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    Function.Surjective (generalCentralLocalizationUnit S (M := N)) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x
  induction x using OreLocalization.ind with
  | _ n s =>
    let y : N := ((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • n
    have hsInv : ((s : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
        GeneralCentralLocalizationRing S) * ((1 : R) /ₒ s) = 1 := by
      rw [OreLocalization.mul_cancel, ← OreLocalization.one_def]
    have hs : (s : R) • y = n := by
      change ((s : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
        GeneralCentralLocalizationRing S) •
          (((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • n) = n
      rw [← mul_smul, hsInv, one_smul]
    refine ⟨y, ?_⟩
    apply MulAction.injective (OreLocalization.numeratorUnit s)
    change generalCentralLocalizationRingMap S (s : R) • generalCentralLocalizationUnit S y =
      ((s : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
        GeneralCentralLocalizationRing S) • (n /ₒ s)
    rw [generalCentralLocalizationRingMap_smul, ← map_smul, hs, OreLocalization.smul_cancel]
    rfl

/-- The original unit of actual restriction is bijective on the full native carriers. -/
theorem generalCentralLocalizationRestrictedUnit_bijective :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    Function.Bijective (generalCentralLocalizationUnit S (M := N)) :=
  ⟨generalCentralLocalizationRestrictedUnit_injective S,
    generalCentralLocalizationRestrictedUnit_surjective S⟩

/-- The actual identity lift recovers the original localized-ring module. -/
noncomputable def generalCentralLocalizationRestrictEquiv :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    GeneralCentralLocalization S N ≃ₗ[GeneralCentralLocalizationRing S] N := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  let F := generalCentralLocalizationLift S (LinearMap.id : N →ₗ[R] N)
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y h
    obtain ⟨n, rfl⟩ := generalCentralLocalizationRestrictedUnit_surjective S x
    obtain ⟨m, rfl⟩ := generalCentralLocalizationRestrictedUnit_surjective S y
    have hnm : n = m := by
      simpa only [F, generalCentralLocalizationLift_unit, LinearMap.id_apply] using h
    exact congrArg (generalCentralLocalizationUnit S) hnm
  · intro n
    exact ⟨generalCentralLocalizationUnit S n, generalCentralLocalizationLift_unit S _ n⟩

/-- The entire forward map is the actual original identity lift. -/
theorem generalCentralLocalizationRestrictEquiv_apply :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ x : GeneralCentralLocalization S N, generalCentralLocalizationRestrictEquiv S x =
      generalCentralLocalizationLift S (LinearMap.id : N →ₗ[R] N) x := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x
  rfl

/-- The forward fraction value is the actual inverse denominator acting on its numerator. -/
theorem generalCentralLocalizationRestrictEquiv_oreDiv :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (n : N) (s : generalCentralLocalizationDenominators S),
      generalCentralLocalizationRestrictEquiv S (n /ₒ s) =
        (OreLocalization.numeratorUnit s)⁻¹ • n := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro n s
  rw [generalCentralLocalizationRestrictEquiv_apply]
  exact generalCentralLocalizationLift_oreDiv_unit S (LinearMap.id : N →ₗ[R] N) n s

/-- The entire inverse is the original linear unit of the same actual restricted module. -/
theorem generalCentralLocalizationRestrictEquiv_symm_apply :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ n : N, (generalCentralLocalizationRestrictEquiv S).symm n =
      generalCentralLocalizationUnit S n := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro n
  apply (generalCentralLocalizationRestrictEquiv S).injective
  rw [LinearEquiv.apply_symm_apply, generalCentralLocalizationRestrictEquiv_apply,
    generalCentralLocalizationLift_unit]
  rfl

/-- The original unit followed by the whole original identity lift is the identity. -/
theorem generalCentralLocalizationRestrictEquiv_unit :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ n : N, generalCentralLocalizationRestrictEquiv S
      (generalCentralLocalizationUnit S n) = n := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro n
  rw [← generalCentralLocalizationRestrictEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The whole original identity lift followed by its original unit is the identity. -/
theorem generalCentralLocalizationRestrictEquiv_unit_apply :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ x : GeneralCentralLocalization S N,
      generalCentralLocalizationUnit S (generalCentralLocalizationRestrictEquiv S x) = x := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro x
  rw [← generalCentralLocalizationRestrictEquiv_symm_apply, LinearEquiv.symm_apply_apply]

end FGModuleCat
