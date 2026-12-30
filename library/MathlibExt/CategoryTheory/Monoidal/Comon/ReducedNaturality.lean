/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedComultiplication

/-!
# Naturality of the reduced coproduct

Comonoid maps induce maps on counit kernels. If they preserve the chosen
coaugmentations, these kernel maps commute with the complement projections
and reduced coproducts. The maps and identities are obtained from actual
kernel descent and the split projection, without a supplied reduced compatibility.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.Reduction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasKernels C]

attribute [local instance] ComonObj.instTensorUnit

variable {X Y Z : C} [ComonObj X] [ComonObj Y] [ComonObj Z]

/-- A comonoid map induces the native map between the two counit kernels. -/
def map (f : X ⟶ Y) [IsComonHom f] : reduced X ⟶ reduced Y :=
  kernel.map ε[X] ε[Y] f (𝟙 (𝟙_ C))
    ((Category.comp_id ε[X]).trans (IsComonHom.hom_counit f).symm)

omit [MonoidalPreadditive C] in
/-- The reduced map followed by inclusion is the original map on the reduced carrier. -/
@[reassoc (attr := simp)]
theorem map_inclusion (f : X ⟶ Y) [IsComonHom f] :
    map f ≫ inclusion Y = inclusion X ≫ f := kernel.lift_ι _ _ _

/-- Reduction preserves identity comonoid maps. -/
@[simp]
theorem map_id : map (𝟙 X) = 𝟙 (reduced X) := by
  apply (cancel_mono (inclusion X)).mp
  rw [map_inclusion, Category.comp_id, Category.id_comp]

/-- Reduction preserves composition of comonoid maps. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsComonHom f] [IsComonHom g] :
    map (f ≫ g) = map f ≫ map g := by
  apply (cancel_mono (inclusion Z)).mp
  calc
    map (f ≫ g) ≫ inclusion Z = inclusion X ≫ (f ≫ g) := map_inclusion (f ≫ g)
    _ = map f ≫ (inclusion Y ≫ g) := (map_inclusion_assoc f g).symm
    _ = map f ≫ (map g ≫ inclusion Z) :=
      congrArg (fun h : reduced Y ⟶ Z => map f ≫ h) (map_inclusion g).symm
    _ = (map f ≫ map g) ≫ inclusion Z :=
      (Category.assoc (map f) (map g) (inclusion Z)).symm

variable (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) [IsComonHom η] [IsComonHom η']

/-- A map preserving the actual coaugmentations commutes with the complement projections. -/
@[reassoc]
theorem projection_naturality (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    projection X η ≫ map f = f ≫ projection Y η' := by
  apply (cancel_mono (inclusion Y)).mp
  calc
    (projection X η ≫ map f) ≫ inclusion Y =
        projection X η ≫ inclusion X ≫ f := by rw [Category.assoc, map_inclusion]
    _ = (𝟙 X - ε[X] ≫ η) ≫ f := by rw [← Category.assoc, projection_inclusion]
    _ = f - ε[X] ≫ η' := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hη]
    _ = f ≫ (𝟙 Y - ε[Y] ≫ η') := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        IsComonHom.hom_counit]
    _ = (f ≫ projection Y η') ≫ inclusion Y := by
      rw [Category.assoc, projection_inclusion]

/-- Coaugmentation-preserving comonoid maps intertwine the reduced coproducts,
by precomposition with the actual split projection. -/
@[reassoc]
theorem comul_naturality (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    map f ≫ comul Y η' = comul X η ≫ (map f ⊗ₘ map f) := by
  let _ : Epi (projection X η) := projection_epi X η
  apply (cancel_epi (projection X η)).mp
  calc
    projection X η ≫ map f ≫ comul Y η' =
        f ≫ projection Y η' ≫ comul Y η' := by rw [projection_naturality_assoc η η' f hη]
    _ = f ≫ Δ[Y] ≫ (projection Y η' ⊗ₘ projection Y η') := by rw [projection_comul]
    _ = Δ[X] ≫ (f ⊗ₘ f) ≫ (projection Y η' ⊗ₘ projection Y η') := by
      rw [← Category.assoc, IsComonHom.hom_comul]
      exact Category.assoc (Δ[X]) (f ⊗ₘ f) (projection Y η' ⊗ₘ projection Y η')
    _ = Δ[X] ≫ ((f ≫ projection Y η') ⊗ₘ (f ≫ projection Y η')) := by
      rw [tensorHom_comp_tensorHom]
    _ = Δ[X] ≫ ((projection X η ≫ map f) ⊗ₘ (projection X η ≫ map f)) := by
      rw [← projection_naturality η η' f hη]
    _ = Δ[X] ≫ (projection X η ⊗ₘ projection X η) ≫ (map f ⊗ₘ map f) := by
      rw [tensorHom_comp_tensorHom]
    _ = projection X η ≫ comul X η ≫ (map f ⊗ₘ map f) := by rw [projection_comul_assoc]

end CategoryTheory.ComonObj.Reduction
