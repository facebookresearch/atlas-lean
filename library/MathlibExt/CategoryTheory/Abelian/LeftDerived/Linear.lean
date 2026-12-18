/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Additive
public import MathlibExt.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Scalar linearity of left-derived functors and natural transformations

Over a semiring `R`, projective resolutions are scalar-linear up to chain homotopy in an
`R`-linear abelian category. Consequently, the left-derived functors of an additive `R`-linear
functor retain scalar linearity in every degree.

Left derivation is also scalar-linear on natural transformations between arbitrary additive
functors into an `R`-linear abelian category. This second assertion does not require a scalar
structure on the source category. Ring, object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace CategoryTheory

universe r u₁ v₁ u₂ v₂

variable (R : Type r) [Semiring R]

section Resolutions

variable (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasProjectiveResolutions C]
  [CategoryTheory.Linear R C]

/-- For a semiring `R` and an `R`-linear abelian category `C` with projective resolutions, the
resolution functor to the homotopy category preserves scalar multiples of morphisms. Lifts of
`r • f` and `r` times a lift of `f` agree up to homotopy. -/
instance projectiveResolutions_linear : (projectiveResolutions C).Linear R where
  map_smul {X Y} f r := by
    dsimp only [projectiveResolutions]
    suffices h : (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (r • f) (projectiveResolution X)
          (projectiveResolution Y)) =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (r • ProjectiveResolution.lift f (projectiveResolution X) (projectiveResolution Y)) by
      rw [h]
      exact (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map_smul r _
    apply HomotopyCategory.eq_of_homotopy
    apply ProjectiveResolution.liftHomotopy (r • f)
    · exact ProjectiveResolution.lift_commutes (r • f) _ _
    · rw [Linear.smul_comp, ProjectiveResolution.lift_commutes f,
        ← Linear.comp_smul, ← Functor.map_smul]

end Resolutions

section Functors

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasProjectiveResolutions C]
  [CategoryTheory.Linear R C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [CategoryTheory.Linear R D]

/-- Every degree of the left-derived functors of an additive scalar-linear functor between
`R`-linear abelian categories is `R`-linear, provided the source has projective resolutions.
No exactness, preservation of projectives or faithfulness is assumed of the input functor. -/
instance Functor.leftDerived_linear (F : C ⥤ D) [F.Additive] [F.Linear R] (n : ℕ) :
    (F.leftDerived n).Linear R := by
  dsimp only [Functor.leftDerived, Functor.leftDerivedToHomotopyCategory]
  infer_instance

end Functors

namespace NatTrans

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasProjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [CategoryTheory.Linear R D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Over a semiring `R`, left derivation preserves scalar multiples of natural transformations
between additive functors into an `R`-linear abelian category. The abelian source needs
projective resolutions, but need not carry an `R`-linear structure. -/
@[simp]
theorem leftDerived_smul (r : R) (α : F ⟶ G) (n : ℕ) :
    NatTrans.leftDerived (r • α) n = r • NatTrans.leftDerived α n := by
  ext X
  let P := projectiveResolution X
  rw [NatTrans.app_smul, ProjectiveResolution.leftDerived_app_eq (r • α) P n,
    ProjectiveResolution.leftDerived_app_eq α P n]
  have h : (NatTrans.mapHomologicalComplex (r • α) (ComplexShape.down ℕ)).app P.complex =
      r • (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex := by
    ext i
    rfl
  rw [h, Functor.map_smul]
  simp only [Linear.comp_smul, Linear.smul_comp]

/-- Derivation in a fixed degree is a scalar-linear map on Hom groups of natural
transformations between additive functors into an `R`-linear abelian category. The abelian source
category needs projective resolutions and no scalar structure. -/
def leftDerivedHomLinearMap (n : ℕ) :
    (F ⟶ G) →ₗ[R] (F.leftDerived n ⟶ G.leftDerived n) where
  toFun α := NatTrans.leftDerived α n
  map_add' α β := NatTrans.leftDerived_add α β n
  map_smul' r α := NatTrans.leftDerived_smul R r α n

end NatTrans

end CategoryTheory
