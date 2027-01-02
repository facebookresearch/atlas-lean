/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.OreLocalization.Ring

/-!
# Native module localization at a central multiplicative set

An arbitrary submonoid of the center of an associative unital ring gives
an Ore set in the original ring. Its native Ore localization retains the
original ring and module scalar actions. Fraction equality is detected by
one further member of the original multiplicative set, and the kernel of
the original linear unit is exactly elementwise central torsion.

Ring and module universes are independent. No nonzero denominator or
nontriviality assumption is imposed. These are module prerequisites for
the quotient in Weibel, II.Application 6.4.1, printed page 120, and the
localization application V.Application 6.1, printed page 406.
-/

@[expose] public section

set_option autoImplicit false

namespace FGModuleCat

universe uR uM

variable {R : Type uR} [Ring R]

/-- The image of the original central multiplicative set in its original ring. -/
def generalCentralLocalizationDenominators (S : Submonoid (Subring.center R)) : Submonoid R :=
  S.map (Subring.center R).subtype.toMonoidHom

variable (S : Submonoid (Subring.center R))

/-- The original central denominator, regarded as a denominator in the original ring. -/
def generalCentralLocalizationDenominatorMap : S →* generalCentralLocalizationDenominators S where
  toFun s := ⟨(s.val : R), Submonoid.mem_map.mpr ⟨s.val, s.property, rfl⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Passing to the ring denominator retains the entire original ring element. -/
@[simp]
theorem generalCentralLocalizationDenominatorMap_coe (s : S) :
    (generalCentralLocalizationDenominatorMap S s : R) = (s.val : R) := rfl

/-- Every denominator comes from the original central multiplicative set. -/
theorem generalCentralLocalizationDenominatorMap_surjective :
    Function.Surjective (generalCentralLocalizationDenominatorMap S) := by
  intro s
  obtain ⟨t, ht, he⟩ := Submonoid.mem_map.mp s.property
  exact ⟨⟨t, ht⟩, Subtype.ext he⟩

/-- Every actual denominator commutes with every element of the original ring. -/
theorem generalCentralLocalizationDenominator_commute
    (s : generalCentralLocalizationDenominators S) (r : R) : (s : R) * r = r * s := by
  obtain ⟨t, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S s
  exact (Subring.mem_center_iff.mp t.val.property r).symm

/-- Centrality supplies both Ore conditions, including for zero denominators. -/
instance generalCentralLocalizationOreSet :
    OreLocalization.OreSet (generalCentralLocalizationDenominators S) where
  ore_right_cancel r t s h :=
    ⟨s, (generalCentralLocalizationDenominator_commute S s r).trans
      (h.trans (generalCentralLocalizationDenominator_commute S s t).symm)⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := generalCentralLocalizationDenominator_commute S s r

/-- The actual Ore numerator supplied by centrality is the original ring element. -/
@[simp]
theorem generalCentralLocalization_oreNum (r : R)
    (s : generalCentralLocalizationDenominators S) : OreLocalization.oreNum r s = r := rfl

/-- The actual Ore denominator supplied by centrality is the original denominator. -/
@[simp]
theorem generalCentralLocalization_oreDenom (r : R)
    (s : generalCentralLocalizationDenominators S) : OreLocalization.oreDenom r s = s := rfl

/-- The native Ore localization of the original module at the original central set. -/
abbrev GeneralCentralLocalization (M : Type uM) [AddCommGroup M] [Module R M] :=
  OreLocalization (generalCentralLocalizationDenominators S) M

/-- The native Ore localization ring, with its original associative ring operations. -/
abbrev GeneralCentralLocalizationRing := GeneralCentralLocalization S R

/-- The actual ring localization map sends a scalar to its numerator over one. -/
abbrev generalCentralLocalizationRingMap : R →+* GeneralCentralLocalizationRing S :=
  OreLocalization.numeratorRingHom

variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- An original module element over an original central denominator. -/
def generalCentralLocalizationMk (m : M) (s : S) : GeneralCentralLocalization S M :=
  m /ₒ generalCentralLocalizationDenominatorMap S s

/-- The original fraction with zero numerator is zero at every denominator. -/
@[simp]
theorem generalCentralLocalizationMk_zero (s : S) :
    generalCentralLocalizationMk S (0 : M) s = 0 :=
  OreLocalization.zero_oreDiv _

/-- Central Ore equality is equality after one original common denominator. -/
theorem generalCentralLocalizationMk_eq_iff (m n : M) (s t : S) :
    generalCentralLocalizationMk S m s = generalCentralLocalizationMk S n t ↔
      ∃ u : S, ((u * t).val : R) • m = ((u * s).val : R) • n := by
  unfold generalCentralLocalizationMk
  rw [OreLocalization.oreDiv_eq_iff]
  constructor
  · rintro ⟨u, v, hm, hd⟩
    obtain ⟨u, rfl⟩ := generalCentralLocalizationDenominatorMap_surjective S u
    change (u.val : R) • n = v • m at hm
    change (u.val : R) * (t.val : R) = v * (s.val : R) at hd
    refine ⟨u, ?_⟩
    change ((u.val : R) * (t.val : R)) • m = ((u.val : R) * (s.val : R)) • n
    calc
      ((u.val : R) * (t.val : R)) • m = (v * (s.val : R)) • m := by rw [hd]
      _ = (s.val : R) • (v • m) := by
        rw [Subring.mem_center_iff.mp s.val.property v, mul_smul]
      _ = (s.val : R) • ((u.val : R) • n) := congrArg (fun x : M => (s.val : R) • x) hm.symm
      _ = ((u.val : R) * (s.val : R)) • n := by
        rw [← mul_smul, (Subring.mem_center_iff.mp s.val.property (u.val : R)).symm]
  · rintro ⟨u, hu⟩
    refine ⟨generalCentralLocalizationDenominatorMap S (u * s), ((u * t).val : R), hu.symm, ?_⟩
    change ((u.val : R) * (s.val : R)) * (t.val : R) =
      ((u.val : R) * (t.val : R)) * (s.val : R)
    rw [mul_assoc, mul_assoc, Subring.mem_center_iff.mp t.val.property (s.val : R)]

/-- A fraction vanishes exactly when an original central member kills its numerator. -/
theorem generalCentralLocalizationMk_eq_zero_iff (m : M) (s : S) :
    generalCentralLocalizationMk S m s = 0 ↔ ∃ t : S, (t.val : R) • m = 0 := by
  simpa only [generalCentralLocalizationMk_zero, mul_one, smul_zero] using
    generalCentralLocalizationMk_eq_iff S m (0 : M) s (1 : S)

/-- The original linear unit of actual module localization. -/
def generalCentralLocalizationUnit : M →ₗ[R] GeneralCentralLocalization S M where
  toFun m := m /ₒ (1 : generalCentralLocalizationDenominators S)
  map_add' _ _ := OreLocalization.add_oreDiv.symm
  map_smul' r m := (OreLocalization.smul_oreDiv_one r m).symm

/-- The original unit is the same original numerator with denominator one. -/
theorem generalCentralLocalizationUnit_apply (m : M) :
    generalCentralLocalizationUnit S m = generalCentralLocalizationMk S m (1 : S) := by
  unfold generalCentralLocalizationUnit generalCentralLocalizationMk
  rw [map_one]
  rfl

/-- Equality of original unit values is detected by one original central annihilator. -/
theorem generalCentralLocalizationUnit_eq_iff (m n : M) :
    generalCentralLocalizationUnit S m = generalCentralLocalizationUnit S n ↔
      ∃ s : S, (s.val : R) • m = (s.val : R) • n := by
  simpa only [generalCentralLocalizationUnit_apply, mul_one] using
    generalCentralLocalizationMk_eq_iff S m n (1 : S) (1 : S)

/-- The actual original linear unit has exactly the elementwise central torsion kernel. -/
theorem generalCentralLocalizationUnit_eq_zero_iff (m : M) :
    generalCentralLocalizationUnit S m = 0 ↔ ∃ s : S, (s.val : R) • m = 0 := by
  rw [generalCentralLocalizationUnit_apply, generalCentralLocalizationMk_eq_zero_iff]

/-- Every original fraction is its inverse denominator acting on the original unit. -/
theorem generalCentralLocalizationMk_as_smul_unit (m : M) (s : S) :
    generalCentralLocalizationMk S m s =
      ((1 : R) /ₒ generalCentralLocalizationDenominatorMap S s : GeneralCentralLocalizationRing S) •
        generalCentralLocalizationUnit S m := by
  change m /ₒ generalCentralLocalizationDenominatorMap S s =
    ((1 : R) /ₒ generalCentralLocalizationDenominatorMap S s) •
      (m /ₒ (1 : generalCentralLocalizationDenominators S))
  rw [OreLocalization.smul_div_one, one_smul]

/-- Restricting the localized module along the actual ring map is the original scalar action. -/
theorem generalCentralLocalizationRingMap_smul (r : R) (m : GeneralCentralLocalization S M) :
    generalCentralLocalizationRingMap S r • m = r • m :=
  OreLocalization.oreDiv_one_smul r m

/-- Every original central denominator is inverted by the actual ring localization map. -/
theorem generalCentralLocalizationRingMap_isUnit (s : S) :
    IsUnit (generalCentralLocalizationRingMap S (s.val : R)) :=
  OreLocalization.numerator_isUnit (generalCentralLocalizationDenominatorMap S s)

end FGModuleCat
