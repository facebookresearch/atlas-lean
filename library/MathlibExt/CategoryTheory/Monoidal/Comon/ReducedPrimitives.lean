/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedNaturality
public import MathlibExt.CategoryTheory.Monoidal.Comon.Primitives
public meta import Mathlib.Tactic.Abel

/-!
# Primitive kernels of a coaugmented comonoid and its reduction

The actual primitive equation of a coaugmented comonoid has zero counit on its
kernel. On the reduced carrier it factors through the tensor of the split reduced
inclusions, with factor the reduced coproduct. The counit projection and inclusion
therefore give inverse maps between the primitive kernel and the reduced-coproduct
kernel. Their equations use only the actual coaugmentation and tensor split maps,
without flatness or tensor preservation of kernels.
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

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]

private theorem rightInsertion_leftCounit :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) ≫ ε[X] ▷ X =
      ε[X] ≫ (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    tensorHom_def, ← rightUnitor_inv_naturality_assoc]

private theorem leftInsertion_leftCounit :
    (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫ ε[X] ▷ X = (λ_ X).inv := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, section_counit,
    Category.comp_id, tensorHom_id, id_whiskerRight, Category.comp_id]

private theorem rightInsertion_rightCounit :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) ≫ X ◁ ε[X] = (ρ_ X).inv := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, section_counit,
    Category.comp_id, id_tensorHom, whiskerLeft_id, Category.comp_id]

private theorem leftInsertion_rightCounit :
    (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫ X ◁ ε[X] =
      ε[X] ≫ (λ_ (𝟙_ C)).inv ≫ η ▷ (𝟙_ C) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    tensorHom_def', ← leftUnitor_inv_naturality_assoc]

/-- The left counit contraction of the primitive equation is the negative
counit followed by the unit and coaugmentation insertion. -/
@[reassoc]
theorem primitive_leftCounit :
    ComonObj.primitiveEquation X η ≫ ε[X] ▷ X =
      -(ε[X] ≫ (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η) := by
  rw [ComonObj.primitiveEquation, Preadditive.sub_comp, Preadditive.add_comp]
  simp only [Category.assoc, ComonObj.counit_comul, rightInsertion_leftCounit,
    leftInsertion_leftCounit]
  abel

/-- The right counit contraction of the primitive equation has the corresponding
negative left-unit coaugmentation insertion. -/
@[reassoc]
theorem primitive_rightCounit :
    ComonObj.primitiveEquation X η ≫ X ◁ ε[X] =
      -(ε[X] ≫ (λ_ (𝟙_ C)).inv ≫ η ▷ (𝟙_ C)) := by
  rw [ComonObj.primitiveEquation, Preadditive.sub_comp, Preadditive.add_comp]
  simp only [Category.assoc, ComonObj.comul_counit, rightInsertion_rightCounit,
    leftInsertion_rightCounit]
  abel

/-- Applying both counits to the primitive equation gives the negative counit
followed by the inverse right unitor of the unit. -/
@[reassoc]
theorem primitive_bothCounits :
    ComonObj.primitiveEquation X η ≫ (ε[X] ⊗ₘ ε[X]) =
      -(ε[X] ≫ (ρ_ (𝟙_ C)).inv) := by
  rw [tensorHom_def, ← Category.assoc, primitive_leftCounit,
    Preadditive.neg_comp]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp, section_counit, whiskerLeft_id, Category.comp_id]

/-- The actual primitive kernel inclusion is killed by the counit. -/
@[reassoc (attr := simp)]
theorem primitiveKernel_counit :
    kernel.ι (ComonObj.primitiveEquation X η) ≫ ε[X] = 0 := by
  have h := congrArg (fun t => t ≫ (ε[X] ⊗ₘ ε[X]))
    (kernel.condition (ComonObj.primitiveEquation X η))
  rw [Category.assoc, primitive_bothCounits, Preadditive.comp_neg, zero_comp] at h
  have hz := neg_eq_zero.mp h
  apply (cancel_mono (ρ_ (𝟙_ C)).inv).mp
  rw [Category.assoc, hz, zero_comp]

/-- Projecting both factors of the primitive equation is the reduced coproduct
after the complement projection; unit-insertion terms are killed by the actual projection. -/
@[reassoc]
theorem primitive_projected :
    ComonObj.primitiveEquation X η ≫ (projection X η ⊗ₘ projection X η) =
      projection X η ≫ comul X η := by
  have hr : (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) ≫
      (projection X η ⊗ₘ projection X η) = 0 := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, coaugmentation_projection,
      MonoidalPreadditive.tensor_zero, comp_zero]
  have hl : (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫
      (projection X η ⊗ₘ projection X η) = 0 := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, coaugmentation_projection,
      MonoidalPreadditive.zero_tensor, comp_zero]
  simp only [ComonObj.primitiveEquation, Preadditive.sub_comp, Preadditive.add_comp,
    Category.assoc]
  rw [hr, hl, zero_add, sub_zero, projection_comul]

/-- A tensor-valued map with zero left and right counit contractions factors
through the explicit tensor projection and inclusion of the reduction. This is
a split-factorization argument, not an assumption that tensor preserves kernels. -/
theorem tensor_factor_reduced {A : C} (f : A ⟶ X ⊗ X)
    (hl : f ≫ ε[X] ▷ X = 0) (hr : f ≫ X ◁ ε[X] = 0) :
    f ≫ (projection X η ⊗ₘ projection X η) ≫ (inclusion X ⊗ₘ inclusion X) = f := by
  have heR : (𝟙 X - ε[X] ≫ η) ▷ X =
      𝟙 (X ⊗ X) - (ε[X] ▷ X ≫ η ▷ X) := by
    change (tensorRight X).map (𝟙 X - ε[X] ≫ η) = _
    rw [Functor.map_sub, Functor.map_id, Functor.map_comp]
    rfl
  have heL : X ◁ (𝟙 X - ε[X] ≫ η) =
      𝟙 (X ⊗ X) - (X ◁ ε[X] ≫ X ◁ η) := by
    change (tensorLeft X).map (𝟙 X - ε[X] ≫ η) = _
    rw [Functor.map_sub, Functor.map_id, Functor.map_comp]
    rfl
  have hfR : f ≫ (𝟙 X - ε[X] ≫ η) ▷ X = f := by
    rw [heR, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hl, zero_comp, sub_zero]
  have hfL : f ≫ X ◁ (𝟙 X - ε[X] ≫ η) = f := by
    rw [heL, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hr, zero_comp, sub_zero]
  rw [tensorHom_comp_tensorHom]
  simp only [projection_inclusion]
  rw [tensorHom_def, ← Category.assoc, hfR, hfL]

/-- On the reduced inclusion, the primitive equation equals the reduced
coproduct followed by the tensor of the actual reduced inclusions. -/
@[reassoc]
theorem inclusion_primitive :
    inclusion X ≫ ComonObj.primitiveEquation X η =
      comul X η ≫ (inclusion X ⊗ₘ inclusion X) := by
  have hl : (inclusion X ≫ ComonObj.primitiveEquation X η) ≫ ε[X] ▷ X = 0 := by
    rw [Category.assoc, primitive_leftCounit, Preadditive.comp_neg, inclusion_counit_assoc]
    change -((0 : reduced X ⟶ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η) = 0
    simpa only [zero_comp] using (neg_zero : -(0 : reduced X ⟶ (𝟙_ C) ⊗ X) = 0)
  have hr : (inclusion X ≫ ComonObj.primitiveEquation X η) ≫ X ◁ ε[X] = 0 := by
    rw [Category.assoc, primitive_rightCounit, Preadditive.comp_neg, inclusion_counit_assoc]
    change -((0 : reduced X ⟶ 𝟙_ C) ≫ (λ_ (𝟙_ C)).inv ≫ η ▷ (𝟙_ C)) = 0
    simpa only [zero_comp] using (neg_zero : -(0 : reduced X ⟶ X ⊗ (𝟙_ C)) = 0)
  have hf := tensor_factor_reduced X η
    (inclusion X ≫ ComonObj.primitiveEquation X η) hl hr
  calc
    _ = (inclusion X ≫ ComonObj.primitiveEquation X η) ≫
        (projection X η ⊗ₘ projection X η) ≫ (inclusion X ⊗ₘ inclusion X) := hf.symm
    _ = inclusion X ≫ projection X η ≫ comul X η ≫
        (inclusion X ⊗ₘ inclusion X) := by rw [Category.assoc, primitive_projected_assoc]
    _ = comul X η ≫ (inclusion X ⊗ₘ inclusion X) := by
      rw [← Category.assoc (inclusion X) (projection X η), inclusion_projection, Category.id_comp]

/-- The actual original coproduct on the reduced inclusion is its two
coaugmentation insertions plus the embedded reduced coproduct. -/
@[reassoc]
theorem inclusion_comul_decomposition :
    inclusion X ≫ Δ[X] =
      (λ_ (reduced X)).inv ≫ (η ⊗ₘ inclusion X) +
        (ρ_ (reduced X)).inv ≫ (inclusion X ⊗ₘ η) +
          comul X η ≫ (inclusion X ⊗ₘ inclusion X) := by
  have h := inclusion_primitive X η
  simp only [ComonObj.primitiveEquation, Preadditive.comp_sub, Preadditive.comp_add] at h
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom] at h
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at h
  have hs := (sub_eq_iff_eq_add).mp h
  exact hs.trans (by abel)

/-- The projection maps the actual primitive kernel into the reduced-coproduct kernel. -/
def primitiveToReduced : kernel (ComonObj.primitiveEquation X η) ⟶ kernel (comul X η) :=
  kernel.lift (comul X η)
    (kernel.ι (ComonObj.primitiveEquation X η) ≫ projection X η) (by
      rw [Category.assoc, ← primitive_projected, ← Category.assoc,
        kernel.condition, zero_comp])

/-- The reduced inclusion maps the reduced-coproduct kernel into the actual primitive kernel. -/
def reducedToPrimitive : kernel (comul X η) ⟶ kernel (ComonObj.primitiveEquation X η) :=
  kernel.lift (ComonObj.primitiveEquation X η) (kernel.ι (comul X η) ≫ inclusion X) (by
    rw [Category.assoc, inclusion_primitive, ← Category.assoc, kernel.condition, zero_comp])

/-- The forward primitive comparison retains its actual projection after inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveToReduced_ι :
    primitiveToReduced X η ≫ kernel.ι (comul X η) =
      kernel.ι (ComonObj.primitiveEquation X η) ≫ projection X η := kernel.lift_ι _ _ _

/-- The backward comparison retains the actual reduced inclusion. -/
@[reassoc (attr := simp)]
theorem reducedToPrimitive_ι :
    reducedToPrimitive X η ≫ kernel.ι (ComonObj.primitiveEquation X η) =
      kernel.ι (comul X η) ≫ inclusion X := kernel.lift_ι _ _ _

/-- The actual primitive kernel and reduced-coproduct kernel are canonically
isomorphic, using the derived split projection and inclusion as inverse maps. -/
def primitiveIso : kernel (ComonObj.primitiveEquation X η) ≅ kernel (comul X η) where
  hom := primitiveToReduced X η
  inv := reducedToPrimitive X η
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (ComonObj.primitiveEquation X η))).mp
    rw [Category.assoc, reducedToPrimitive_ι, ← Category.assoc, primitiveToReduced_ι,
      Category.assoc, projection_inclusion, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, primitiveKernel_counit, zero_comp, sub_zero, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (comul X η))).mp
    rw [Category.assoc, primitiveToReduced_ι, ← Category.assoc, reducedToPrimitive_ι,
      Category.assoc, inclusion_projection, Category.comp_id, Category.id_comp]

variable {Y : C} [ComonObj Y] (η' : 𝟙_ C ⟶ Y) [IsComonHom η']

/-- A coaugmentation-preserving comonoid map gives the canonical map of
reduced-coproduct primitive kernels, using the derived reduced naturality square. -/
def reducedPrimitivesMap (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    kernel (comul X η) ⟶ kernel (comul Y η') :=
  kernel.map (comul X η) (comul Y η') (map f) (map f ⊗ₘ map f)
    (comul_naturality η η' f hη).symm

/-- The reduced primitive map retains the actual counit-kernel map after inclusion. -/
@[reassoc (attr := simp)]
theorem reducedPrimitivesMap_ι (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    reducedPrimitivesMap X η η' f hη ≫ kernel.ι (comul Y η') =
      kernel.ι (comul X η) ≫ map f := kernel.lift_ι _ _ _

/-- The primitive-kernel isomorphism is natural for actual comonoid maps
preserving the chosen coaugmentations, without a reduced-compatibility premise. -/
@[reassoc]
theorem primitiveIso_naturality (f : X ⟶ Y) [IsComonHom f] (hη : η ≫ f = η') :
    ComonObj.primitivesMap η η' f hη ≫ (primitiveIso Y η').hom =
      (primitiveIso X η).hom ≫ reducedPrimitivesMap X η η' f hη := by
  let iX : ComonObj.primitives X η ⟶ X := kernel.ι (ComonObj.primitiveEquation X η)
  let iY : ComonObj.primitives Y η' ⟶ Y := kernel.ι (ComonObj.primitiveEquation Y η')
  let a : ComonObj.primitives X η ⟶ ComonObj.primitives Y η' :=
    ComonObj.primitivesMap η η' f hη
  let sX : ComonObj.primitives X η ⟶ kernel (comul X η) := (primitiveIso X η).hom
  let sY : ComonObj.primitives Y η' ⟶ kernel (comul Y η') := (primitiveIso Y η').hom
  have ha : a ≫ iY = iX ≫ f := ComonObj.primitivesMap_ι η η' f hη
  have hX : sX ≫ kernel.ι (comul X η) = iX ≫ projection X η := primitiveToReduced_ι X η
  have hY : sY ≫ kernel.ι (comul Y η') = iY ≫ projection Y η' :=
    primitiveToReduced_ι Y η'
  change a ≫ sY = sX ≫ reducedPrimitivesMap X η η' f hη
  apply (cancel_mono (kernel.ι (comul Y η'))).mp
  simp only [Category.assoc]
  rw [hY, ← Category.assoc a iY, ha, Category.assoc iX f,
    ← projection_naturality η η' f hη, reducedPrimitivesMap_ι,
    ← Category.assoc sX (kernel.ι (comul X η)), hX, Category.assoc iX (projection X η)]

end CategoryTheory.ComonObj.Reduction
