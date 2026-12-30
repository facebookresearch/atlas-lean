/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationBasic

/-!
# Original linear maps on central Ore localizations

The native `OreLocalization.liftExpand` descends an original linear map
to actual localized fractions. The resulting map is linear over the
actual localized ring. It retains identity, composition, addition and
the original linear unit triangle, with independent module universes.

The original unit generates the localized module over the localized
ring, so its values determine every localized linear map. These are the
original module maps used in the quotient of Weibel, II.Application 6.4.1,
printed page 120.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uM uN uP

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

/-- The native Ore expansion lift of an original linear map on module numerators. -/
def generalCentralLocalizationMapFun (f : M →ₗ[R] N) :
    GeneralCentralLocalization S M → GeneralCentralLocalization S N :=
  OreLocalization.liftExpand
    (fun m (s : generalCentralLocalizationDenominators S) => f m /ₒ s)
    (fun m r s hs => by
      rw [map_smul]
      exact OreLocalization.expand (f m) s r hs)

/-- The actual quotient lift retains the original numerator map and denominator. -/
@[simp]
theorem generalCentralLocalizationMapFun_oreDiv (f : M →ₗ[R] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationMapFun S f (m /ₒ s) = f m /ₒ s :=
  OreLocalization.liftExpand_of m s

/-- An original linear map induces a map linear over the actual localized ring. -/
def generalCentralLocalizationMap (f : M →ₗ[R] N) :
    GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S]
      GeneralCentralLocalization S N where
  toFun := generalCentralLocalizationMapFun S f
  map_add' x y := by
    induction x using OreLocalization.ind with
    | _ m s =>
      induction y using OreLocalization.ind with
      | _ n t =>
        simp only [OreLocalization.oreDiv_add_oreDiv, generalCentralLocalizationMapFun_oreDiv,
          map_add, Submonoid.smul_def, map_smul]
  map_smul' r x := by
    induction r using OreLocalization.ind with
    | _ a s =>
      induction x using OreLocalization.ind with
      | _ m t =>
        simp only [RingHom.id_apply, OreLocalization.oreDiv_smul_oreDiv,
          generalCentralLocalizationMapFun_oreDiv, map_smul]

/-- The original localized linear map has the actual native fraction formula. -/
@[simp]
theorem generalCentralLocalizationMap_oreDiv (f : M →ₗ[R] N) (m : M)
    (s : generalCentralLocalizationDenominators S) :
    generalCentralLocalizationMap S f (m /ₒ s) = f m /ₒ s :=
  generalCentralLocalizationMapFun_oreDiv S f m s

/-- Every original central fraction keeps its denominator under the original localized map. -/
@[simp]
theorem generalCentralLocalizationMap_mk (f : M →ₗ[R] N) (m : M) (s : S) :
    generalCentralLocalizationMap S f (generalCentralLocalizationMk S m s) =
      generalCentralLocalizationMk S (f m) s :=
  generalCentralLocalizationMap_oreDiv S f m (generalCentralLocalizationDenominatorMap S s)

/-- The localized identity is the identity on the same actual localized module. -/
@[simp]
theorem generalCentralLocalizationMap_id :
    generalCentralLocalizationMap S (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s => rfl

/-- Original composition is retained by the entire actual localized maps. -/
theorem generalCentralLocalizationMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    generalCentralLocalizationMap S (g.comp f) =
      (generalCentralLocalizationMap S g).comp (generalCentralLocalizationMap S f) := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s => rfl

/-- Localizing the zero original map gives the zero map on actual localized modules. -/
@[simp]
theorem generalCentralLocalizationMap_zero :
    generalCentralLocalizationMap S (0 : M →ₗ[R] N) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s =>
    simp only [generalCentralLocalizationMap_oreDiv, LinearMap.zero_apply,
      OreLocalization.zero_oreDiv]

/-- The actual localized map preserves addition of original linear maps. -/
theorem generalCentralLocalizationMap_add (f g : M →ₗ[R] N) :
    generalCentralLocalizationMap S (f + g) =
      generalCentralLocalizationMap S f + generalCentralLocalizationMap S g := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s =>
    simp only [generalCentralLocalizationMap_oreDiv, LinearMap.add_apply,
      OreLocalization.add_oreDiv]

/-- The original localization operation is additive on the actual groups of linear maps. -/
def generalCentralLocalizationMapHom :
    (M →ₗ[R] N) →+ (GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S]
      GeneralCentralLocalization S N) where
  toFun := generalCentralLocalizationMap S
  map_zero' := generalCentralLocalizationMap_zero S
  map_add' := generalCentralLocalizationMap_add S

/-- The literal original unit naturality formula on every original module element. -/
@[simp]
theorem generalCentralLocalizationMap_unit (f : M →ₗ[R] N) (m : M) :
    generalCentralLocalizationMap S f (generalCentralLocalizationUnit S m) =
      generalCentralLocalizationUnit S (f m) := rfl

/-- The whole original linear unit triangle, with genuine restriction of localized scalars. -/
theorem generalCentralLocalizationMap_unit_comp (f : M →ₗ[R] N) :
    (generalCentralLocalizationMap S f).restrictScalars R ∘ₗ generalCentralLocalizationUnit S =
      generalCentralLocalizationUnit S ∘ₗ f :=
  LinearMap.ext (generalCentralLocalizationMap_unit S f)

/-- Actual localized linear maps are determined by their values on the original unit. -/
theorem generalCentralLocalizationLinearMap_ext
    (f g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S]
      GeneralCentralLocalization S N)
    (h : ∀ m : M, f (generalCentralLocalizationUnit S m) = g (generalCentralLocalizationUnit S m)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using OreLocalization.ind with
  | _ m s =>
    obtain ⟨s, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
    change f (generalCentralLocalizationMk S m s) = g (generalCentralLocalizationMk S m s)
    simp only [generalCentralLocalizationMk_as_smul_unit, map_smul, h]

/-- The original numerator map and unit triangle uniquely determine its actual localization. -/
theorem generalCentralLocalizationMap_unique (f : M →ₗ[R] N)
    (g : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S]
      GeneralCentralLocalization S N)
    (h : ∀ m : M, g (generalCentralLocalizationUnit S m) = generalCentralLocalizationUnit S (f m)) :
    g = generalCentralLocalizationMap S f := by
  apply generalCentralLocalizationLinearMap_ext S
  intro m
  rw [h, generalCentralLocalizationMap_unit]

end FGModuleCat
