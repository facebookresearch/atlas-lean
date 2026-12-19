/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainAssociatedGraded
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Exact quotient rows of the ideal-power cochain filtration

The coefficient short exact row maps to a short exact row of cochain
complexes. Its first object is canonically the cochains of the next ideal power.
The cochain quotient projection is therefore the cokernel of the adjacent
filtration inclusion. This identifies the associated-graded complex with
the quotient-coefficient cochains by the uniqueness of that cokernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory Limits
open Representation.StableIdealPowerProducts

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The coefficient quotient row mapped by the cochains functor. -/
abbrev cochainQuotientRow (a : ℕ) : ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  (powerQuotientRow k α I hI a).map (cochainsFunctor k G)

/-- The coefficient quotient row stays short exact on cochains. -/
theorem cochainQuotientRow_shortExact (a : ℕ) : (cochainQuotientRow k G α I hI a).ShortExact :=
  map_cochainsFunctor_shortExact (powerQuotientRow_shortExact k α I hI a)

/-- The first cochain coefficient in the quotient row is the next ideal power. -/
def nextCochainsIso (a : ℕ) :
    (cochainQuotientRow k G α I hI a).X₁ ≅ powerCochains k G α I hI (a + 1) :=
  (cochainsFunctor k G).mapIso (nextPowerIso k α I hI a)

/-- The first coefficient map is the adjacent ideal-power inclusion after
 identifying its source with the next power. -/
theorem coefficientFirst_eq (a : ℕ) :
    (nextPowerIso k α I hI a).hom ≫ coefficientRestriction k G α I hI (Nat.le_succ a) =
      (powerQuotientRow k α I hI a).f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The first cochain row map is the adjacent filtration inclusion through its actual
 next-power source identification. -/
theorem nextCochainsIso_hom_first (a : ℕ) :
    (nextCochainsIso k G α I hI a).hom ≫
        cochainRestriction k G α I hI (Nat.le_succ a) =
      (cochainQuotientRow k G α I hI a).f := by
  change (cochainsFunctor k G).map (nextPowerIso k α I hI a).hom ≫
    (cochainsFunctor k G).map (coefficientRestriction k G α I hI (Nat.le_succ a)) = _
  rw [← (cochainsFunctor k G).map_comp, coefficientFirst_eq] <;> rfl

/-- The adjacent filtration inclusion is annihilated by the quotient projection. -/
theorem cochainRestriction_projection_zero (a : ℕ) :
    cochainRestriction k G α I hI (Nat.le_succ a) ≫
      cochainProjection k G α I hI a = 0 := by
  apply (cancel_epi (nextCochainsIso k G α I hI a).hom).mp
  rw [← Category.assoc, nextCochainsIso_hom_first,
    (cochainQuotientRow k G α I hI a).zero, comp_zero]

/-- The adjacent filtration inclusion followed by its graded-coefficient projection. -/
def restrictionRow (a : ℕ) : ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk (cochainRestriction k G α I hI (Nat.le_succ a))
    (cochainProjection k G α I hI a) (cochainRestriction_projection_zero k G α I hI a)

/-- The adjacent filtration row is isomorphic to the coefficient quotient row. -/
def restrictionRowIso (a : ℕ) :
    restrictionRow k G α I hI a ≅ cochainQuotientRow k G α I hI a :=
  ShortComplex.isoMk (nextCochainsIso k G α I hI a).symm (Iso.refl _) (Iso.refl _)
    (by
      simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rw [← nextCochainsIso_hom_first, Iso.inv_hom_id_assoc])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

/-- The adjacent filtration inclusion and the quotient-cochain map are short exact. -/
theorem restrictionRow_shortExact (a : ℕ) : (restrictionRow k G α I hI a).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (restrictionRowIso k G α I hI a)).mpr
    (cochainQuotientRow_shortExact k G α I hI a)

/-- The quotient-cochain projection is a cokernel of the adjacent filtration inclusion. -/
def restrictionIsCokernel (a : ℕ) :
    IsColimit (CokernelCofork.ofπ (cochainProjection k G α I hI a)
      (cochainRestriction_projection_zero k G α I hI a)) :=
  (restrictionRow_shortExact k G α I hI a).gIsCokernel

/-- The cokernel of the filtration inclusion is canonically the graded
 coefficient cochain complex. -/
def associatedGradedCokernelIso (a : ℕ) :
    cokernel (cochainRestriction k G α I hI (Nat.le_succ a)) ≅ gradedCochains k G α I hI a :=
  IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel (cochainRestriction k G α I hI (Nat.le_succ a)))
    (restrictionIsCokernel k G α I hI a)

/-- The quotient-cochain projection is epic by the exact row. -/
instance cochainProjection_epi (a : ℕ) : Epi (cochainProjection k G α I hI a) :=
  (restrictionRow_shortExact k G α I hI a).epi_g

/-- The adjacent filtration inclusion is monic by the exact row. -/
instance cochainRestriction_succ_mono (a : ℕ) :
    Mono (cochainRestriction k G α I hI (Nat.le_succ a)) :=
  (restrictionRow_shortExact k G α I hI a).mono_f

end groupCohomology.IdealPowerFiltration
