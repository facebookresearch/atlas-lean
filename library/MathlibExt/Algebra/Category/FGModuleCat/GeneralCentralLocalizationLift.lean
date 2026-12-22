/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationMap
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Module.RingHom

/-!
# The original universal linear lift for central module localization

Restrict an actual localized-ring module along the original ring map.
An original linear map into that restriction extends to the actual
localized module by the native Ore expansion lift. Its fraction value
is the actual inverse denominator acting on the original numerator map.

Native denominator units prove descent, addition and linearity over the
actual localized ring. The original unit triangle and uniqueness retain
these same maps. Ring and source/target module universes are independent.
This is the module universal property in Weibel, II.Application 6.4.1,
printed page 120.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uM uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))

/-- Actual restriction of a localized-ring module along the original ring localization map. -/
@[instance_reducible]
def generalCentralLocalizationRestrictModule (N : Type uN) [AddCommGroup N]
    [Module (GeneralCentralLocalizationRing S) N] : Module R N :=
  Module.compHom N (generalCentralLocalizationRingMap S)

variable {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

/-- The original linear unit is semilinear for its actual ring localization map. -/
def generalCentralLocalizationUnitSemilinear :
    M →ₛₗ[generalCentralLocalizationRingMap S] GeneralCentralLocalization S M where
  __ := (generalCentralLocalizationUnit S).toAddMonoidHom
  map_smul' r m :=
    ((generalCentralLocalizationUnit S).map_smul r m).trans
      (generalCentralLocalizationRingMap_smul S r (generalCentralLocalizationUnit S m)).symm

/-- Native Ore expansion descends the original inverse-denominator formula. -/
def generalCentralLocalizationLiftSemilinearFun
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) : GeneralCentralLocalization S M → N :=
  OreLocalization.liftExpand
    (fun m (s : generalCentralLocalizationDenominators S) =>
      ((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m)
    (fun m r s hs => by
      let t : generalCentralLocalizationDenominators S := ⟨r * s, hs⟩
      apply MulAction.injective (OreLocalization.numeratorUnit t)
      change ((t : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
          GeneralCentralLocalizationRing S) •
          (((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m) =
        ((t : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
          GeneralCentralLocalizationRing S) •
          (((1 : R) /ₒ t : GeneralCentralLocalizationRing S) • f (r • m))
      have ht : ((t : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
          GeneralCentralLocalizationRing S) * ((1 : R) /ₒ s) =
          r /ₒ (1 : generalCentralLocalizationDenominators S) := by
        change ((r * (s : R)) /ₒ (1 : generalCentralLocalizationDenominators S)) *
          ((1 : R) /ₒ s) = r /ₒ (1 : generalCentralLocalizationDenominators S)
        simpa only [mul_one] using
          (OreLocalization.mul_cancel' (r₁ := r) (r₂ := (1 : R))
            (s := s) (t := (1 : generalCentralLocalizationDenominators S)))
      have htInv : ((t : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
          GeneralCentralLocalizationRing S) * ((1 : R) /ₒ t) = 1 := by
        rw [OreLocalization.mul_cancel, ← OreLocalization.one_def]
      rw [← mul_smul, ht, ← mul_smul, htInv,
        one_smul, map_smulₛₗ f]
      rfl)

/-- The actual native fraction retains its original inverse denominator and numerator image. -/
@[simp]
theorem generalCentralLocalizationLiftSemilinearFun_oreDiv
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationLiftSemilinearFun S f (m /ₒ s) =
      ((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m :=
  OreLocalization.liftExpand_of m s

/-- The original universal lift is linear over the actual localized ring. -/
def generalCentralLocalizationLiftSemilinear (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) :
    GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N where
  toFun := generalCentralLocalizationLiftSemilinearFun S f
  map_add' x y := by
    induction x using OreLocalization.ind with
    | _ m s =>
      induction y using OreLocalization.ind with
      | _ n t =>
        simp only [OreLocalization.oreDiv_add_oreDiv, generalCentralLocalization_oreNum,
          generalCentralLocalization_oreDenom, generalCentralLocalizationLiftSemilinearFun_oreDiv,
          Submonoid.smul_def]
        let c := OreLocalization.numeratorUnit (t * s)
        apply MulAction.injective c
        change (c : GeneralCentralLocalizationRing S) •
            (((1 : R) /ₒ (t * s) : GeneralCentralLocalizationRing S) •
              f ((t : R) • m + (s : R) • n)) =
          (c : GeneralCentralLocalizationRing S) •
            (((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m +
              ((1 : R) /ₒ t : GeneralCentralLocalizationRing S) • f n)
        have hs : (c : GeneralCentralLocalizationRing S) * ((1 : R) /ₒ s) =
            (t : R) /ₒ (1 : generalCentralLocalizationDenominators S) := by
          change (((t : R) * (s : R)) /ₒ (1 : generalCentralLocalizationDenominators S)) *
            ((1 : R) /ₒ s) = (t : R) /ₒ (1 : generalCentralLocalizationDenominators S)
          simpa only [mul_one] using
            (OreLocalization.mul_cancel' (r₁ := (t : R)) (r₂ := (1 : R))
              (s := s) (t := (1 : generalCentralLocalizationDenominators S)))
        have ht : (c : GeneralCentralLocalizationRing S) * ((1 : R) /ₒ t) =
            (s : R) /ₒ (1 : generalCentralLocalizationDenominators S) := by
          change (((t : R) * (s : R)) /ₒ (1 : generalCentralLocalizationDenominators S)) *
            ((1 : R) /ₒ t) = (s : R) /ₒ (1 : generalCentralLocalizationDenominators S)
          rw [generalCentralLocalizationDenominator_commute S t (s : R)]
          simpa only [mul_one] using
            (OreLocalization.mul_cancel' (r₁ := (s : R)) (r₂ := (1 : R))
              (s := t) (t := (1 : generalCentralLocalizationDenominators S)))
        have hcInv : (c : GeneralCentralLocalizationRing S) * ((1 : R) /ₒ (t * s)) = 1 := by
          change ((↑(t * s) : R) /ₒ (1 : generalCentralLocalizationDenominators S)) *
            ((1 : R) /ₒ (t * s)) = 1
          rw [OreLocalization.mul_cancel, ← OreLocalization.one_def]
        rw [← mul_smul, hcInv, one_smul, smul_add, ← mul_smul, hs, ← mul_smul, ht,
          map_add, map_smulₛₗ f, map_smulₛₗ f]
        rfl
  map_smul' a x := by
    induction a using OreLocalization.ind with
    | _ r s =>
      induction x using OreLocalization.ind with
      | _ m t =>
        simp only [RingHom.id_apply, OreLocalization.oreDiv_smul_oreDiv,
          generalCentralLocalization_oreNum, generalCentralLocalization_oreDenom,
          generalCentralLocalizationLiftSemilinearFun_oreDiv]
        let c := OreLocalization.numeratorUnit (t * s)
        apply MulAction.injective c
        change (c : GeneralCentralLocalizationRing S) •
            (((1 : R) /ₒ (t * s) : GeneralCentralLocalizationRing S) • f (r • m)) =
          (c : GeneralCentralLocalizationRing S) •
            ((r /ₒ s : GeneralCentralLocalizationRing S) •
              (((1 : R) /ₒ t : GeneralCentralLocalizationRing S) • f m))
        have hc : ((c : GeneralCentralLocalizationRing S) * (r /ₒ s)) *
            ((1 : R) /ₒ t) = r /ₒ (1 : generalCentralLocalizationDenominators S) := by
          change ((((t : R) * (s : R)) /ₒ (1 : generalCentralLocalizationDenominators S)) *
            (r /ₒ s)) * ((1 : R) /ₒ t) =
              r /ₒ (1 : generalCentralLocalizationDenominators S)
          rw [OreLocalization.mul_cancel', generalCentralLocalizationDenominator_commute S t r,
            OreLocalization.mul_cancel', mul_one]
        have hcInv : (c : GeneralCentralLocalizationRing S) * ((1 : R) /ₒ (t * s)) = 1 := by
          change ((↑(t * s) : R) /ₒ (1 : generalCentralLocalizationDenominators S)) *
            ((1 : R) /ₒ (t * s)) = 1
          rw [OreLocalization.mul_cancel, ← OreLocalization.one_def]
        rw [← mul_smul, hcInv, one_smul, ← mul_smul, ← mul_smul, hc, map_smulₛₗ f]
        rfl

/-- The original universal linear lift has its native inverse-denominator fraction formula. -/
@[simp]
theorem generalCentralLocalizationLiftSemilinear_oreDiv
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationLiftSemilinear S f (m /ₒ s) =
      ((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m :=
  generalCentralLocalizationLiftSemilinearFun_oreDiv S f m s

/-- The fraction value uses the inverse of the actual native numerator unit. -/
theorem generalCentralLocalizationLiftSemilinear_oreDiv_unit
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationLiftSemilinear S f (m /ₒ s) =
      (OreLocalization.numeratorUnit s)⁻¹ • f m :=
  generalCentralLocalizationLiftSemilinear_oreDiv S f m s

/-- The original unit triangle is literal on every original source element. -/
@[simp]
theorem generalCentralLocalizationLiftSemilinear_unit
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) (m : M) :
    generalCentralLocalizationLiftSemilinear S f (generalCentralLocalizationUnit S m) = f m := by
  change ((1 : R) /ₒ (1 : generalCentralLocalizationDenominators S) :
    GeneralCentralLocalizationRing S) • f m = f m
  rw [← OreLocalization.one_def, one_smul]

/-- The complete original semilinear unit triangle retains the actual ring map. -/
theorem generalCentralLocalizationLiftSemilinear_unit_comp
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N) :
    (generalCentralLocalizationLiftSemilinear S f).comp
        (generalCentralLocalizationUnitSemilinear S) = f :=
  LinearMap.ext (generalCentralLocalizationLiftSemilinear_unit S f)

/-- The same original unit triangle uniquely determines the actual localized linear lift. -/
theorem generalCentralLocalizationLiftSemilinear_unique
    (f : M →ₛₗ[generalCentralLocalizationRingMap S] N)
    (g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N)
    (h : ∀ m : M, g (generalCentralLocalizationUnit S m) = f m) :
    g = generalCentralLocalizationLiftSemilinear S f := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s =>
    obtain ⟨s, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
    change g (generalCentralLocalizationMk S m s) =
      generalCentralLocalizationLiftSemilinear S f (generalCentralLocalizationMk S m s)
    simp only [generalCentralLocalizationMk_as_smul_unit, map_smul, h,
      generalCentralLocalizationLiftSemilinear_unit]

/-- The actual original restricted action has its derived scalar tower. -/
theorem generalCentralLocalizationRestrictScalarTower :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    IsScalarTower R (GeneralCentralLocalizationRing S) N := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  refine ⟨fun r a n => ?_⟩
  change (r • a) • n = generalCentralLocalizationRingMap S r • (a • n)
  rw [← generalCentralLocalizationRingMap_smul S r a]
  exact smul_assoc _ _ _

/-- An original linear map into actual restriction is semilinear for the original ring map. -/
def generalCentralLocalizationLinearToSemilinear :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    (M →ₗ[R] N) → (M →ₛₗ[generalCentralLocalizationRingMap S] N) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f
  exact
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r m => f.map_smul r m }

/-- The original linear universal lift uses the actual canonical restriction action. -/
def generalCentralLocalizationLift :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    (M →ₗ[R] N) → (GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N) := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f
  exact generalCentralLocalizationLiftSemilinear S
    (generalCentralLocalizationLinearToSemilinear S f)

/-- Every original restricted-target fraction retains its actual inverse denominator. -/
theorem generalCentralLocalizationLift_oreDiv :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N) (m : M) (s : generalCentralLocalizationDenominators S),
      generalCentralLocalizationLift S f (m /ₒ s) =
        ((1 : R) /ₒ s : GeneralCentralLocalizationRing S) • f m := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f m s
  exact generalCentralLocalizationLiftSemilinear_oreDiv S
    (generalCentralLocalizationLinearToSemilinear S f) m s

/-- The original linear lift retains the inverse of the actual native numerator unit. -/
theorem generalCentralLocalizationLift_oreDiv_unit :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N) (m : M) (s : generalCentralLocalizationDenominators S),
      generalCentralLocalizationLift S f (m /ₒ s) = (OreLocalization.numeratorUnit s)⁻¹ • f m := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f m s
  exact generalCentralLocalizationLift_oreDiv S f m s

/-- The original linear lift has its literal original unit value. -/
theorem generalCentralLocalizationLift_unit :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N) (m : M),
      generalCentralLocalizationLift S f (generalCentralLocalizationUnit S m) = f m := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f m
  exact generalCentralLocalizationLiftSemilinear_unit S
    (generalCentralLocalizationLinearToSemilinear S f) m

/-- The entire original linear unit triangle uses actual canonical scalar restriction. -/
theorem generalCentralLocalizationLift_unit_comp :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    letI : IsScalarTower R (GeneralCentralLocalizationRing S) N :=
      generalCentralLocalizationRestrictScalarTower S
    ∀ f : M →ₗ[R] N, (generalCentralLocalizationLift S f).restrictScalars R ∘ₗ
      generalCentralLocalizationUnit S = f := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  let : IsScalarTower R (GeneralCentralLocalizationRing S) N :=
    generalCentralLocalizationRestrictScalarTower S
  intro f
  exact LinearMap.ext (generalCentralLocalizationLift_unit S f)

/-- The same original unit triangle uniquely determines the actual linear lift. -/
theorem generalCentralLocalizationLift_unique :
    letI : Module R N := generalCentralLocalizationRestrictModule S N
    ∀ (f : M →ₗ[R] N)
      (g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N),
      (∀ m : M, g (generalCentralLocalizationUnit S m) = f m) →
        g = generalCentralLocalizationLift S f := by
  let : Module R N := generalCentralLocalizationRestrictModule S N
  intro f g h
  exact generalCentralLocalizationLiftSemilinear_unique S
    (generalCentralLocalizationLinearToSemilinear S f) g h

end FGModuleCat
