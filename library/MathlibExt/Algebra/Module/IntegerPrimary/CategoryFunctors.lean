/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.CategoryCharts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Native integer primary support and quotient coefficient functors

The original ring-linear restrictions and native quotient descents form additive
functors on the original module category. Their actual subtype and quotient maps
are natural transformations from and to the original identity functor. Both the
coefficient ring and module carrier universes remain explicit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

variable (R : Type u) [Ring R] (p : ℤ)

/-- Native integer primary support retains the original module-category coefficient maps. -/
def integerPrimaryFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (Submodule.integerPrimaryOverRing R M p)
  map f := ofHom (Submodule.integerPrimaryOverRingMap R p f.hom)
  map_id M := by
    apply hom_ext
    simp [Submodule.integerPrimaryOverRingMap_id]
  map_comp f g := by
    apply hom_ext
    simp [Submodule.integerPrimaryOverRingMap_comp, ModuleCat.hom_comp]

/-- The actual native primary quotient retains the original module-category coefficient maps. -/
def integerPrimaryQuotientFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (M ⧸ Submodule.integerPrimaryOverRing R M p)
  map f := ofHom (Submodule.integerPrimaryQuotientMap R p f.hom)
  map_id M := by
    apply hom_ext
    simp [Submodule.integerPrimaryQuotientMap_id]
  map_comp f g := by
    apply hom_ext
    simp [Submodule.integerPrimaryQuotientMap_comp, ModuleCat.hom_comp]

/-- The original primary subtype inclusion is natural in the original coefficient map. -/
def integerPrimarySubtype : integerPrimaryFunctor R p ⟶ 𝟭 (ModuleCat.{v} R) where
  app M := ofHom (Submodule.integerPrimaryOverRing R M p).subtype
  naturality f := by
    apply hom_ext
    exact Submodule.integerPrimaryOverRingMap_subtype R p f.hom

/-- The original primary quotient projection is natural in the original coefficient map. -/
def integerPrimaryProjection : 𝟭 (ModuleCat.{v} R) ⟶ integerPrimaryQuotientFunctor R p where
  app M := ofHom (Submodule.integerPrimaryOverRing R M p).mkQ
  naturality f := by
    apply hom_ext
    exact (Submodule.integerPrimaryQuotientMap_comp_mkQ R p f.hom).symm

/-- The native primary coefficient construction preserves original coefficient sums. -/
instance integerPrimaryFunctor_additive : (integerPrimaryFunctor R p).Additive where
  map_add f g := by
    apply hom_ext
    exact Submodule.integerPrimaryOverRingMap_add R p f.hom g.hom

/-- The native primary quotient construction preserves original coefficient sums. -/
instance integerPrimaryQuotientFunctor_additive : (integerPrimaryQuotientFunctor R p).Additive where
  map_add f g := by
    apply hom_ext
    exact Submodule.integerPrimaryQuotientMap_add R p f.hom g.hom

/-- The actual original inclusion and quotient projection compose to zero. -/
theorem integerPrimarySubtype_projection_zero (M : ModuleCat.{v} R) :
    (integerPrimarySubtype R p).app M ≫ (integerPrimaryProjection R p).app M = 0 := by
  apply hom_ext
  ext x
  simp [integerPrimarySubtype, integerPrimaryProjection]

/-- Every original primary subtype component is monic. -/
instance integerPrimarySubtype_mono (M : ModuleCat.{v} R) :
    Mono ((integerPrimarySubtype R p).app M) := by
  apply (mono_iff_injective _).2
  exact Submodule.injective_subtype _

/-- Every original primary quotient projection component is epic. -/
instance integerPrimaryProjection_epi (M : ModuleCat.{v} R) :
    Epi ((integerPrimaryProjection R p).app M) := by
  apply (epi_iff_surjective _).2
  exact Submodule.mkQ_surjective _

end ModuleCat
