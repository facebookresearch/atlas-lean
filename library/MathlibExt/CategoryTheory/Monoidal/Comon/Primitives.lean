/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Primitive kernels of a comonoid

In a preadditive monoidal category, a comonoid C and a chosen map η from the
tensor unit have primitive equation Δ_C minus the two unit-insertion terms.
An additive strong monoidal functor transports this equation through its inverse
tensor map. Native kernel comparison therefore gives a natural primitive map,
and kernel preservation makes that map an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v w z

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The categorical primitive equation of a comonoid and a chosen unit map is
its coproduct minus the right and left unit-insertion maps. -/
def primitiveEquation (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) : X ⟶ X ⊗ X :=
  Δ[X] - ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) + (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X))

private theorem rightInsertion_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η) ≫ (f ⊗ₘ f) =
      f ≫ (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η') := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, hη, tensorHom_def,
    ← rightUnitor_inv_naturality_assoc, id_tensorHom]

private theorem leftInsertion_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    (λ_ X).inv ≫ (η ⊗ₘ 𝟙 X) ≫ (f ⊗ₘ f) =
      f ≫ (λ_ Y).inv ≫ (η' ⊗ₘ 𝟙 Y) := by
  rw [tensorHom_comp_tensorHom, Category.id_comp, hη, tensorHom_def',
    ← leftUnitor_inv_naturality_assoc, tensorHom_id]

/-- Comonoid maps preserving two chosen unit maps intertwine the primitive equations. -/
@[reassoc]
theorem primitiveEquation_naturality {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    primitiveEquation X η ≫ (f ⊗ₘ f) = f ≫ primitiveEquation Y η' := by
  simp only [primitiveEquation, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.assoc]
  rw [IsComonHom.hom_comul, rightInsertion_naturality η η' f hη,
    leftInsertion_naturality η η' f hη]

variable {D : Type w} [Category.{z} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

/--
The native image comonoid uses the actual inverse tensor comparison and inverse unit map of the
strong monoidal functor.
-/
local instance mappedComonoid (X : C) [ComonObj X] : ComonObj (F.obj X) :=
  Functor.obj.instComonObj X F

/-- The chosen unit map transported by a strong monoidal functor uses its actual
unit comparison followed by the image of that map. -/
def primitivePoint {X : C} (η : 𝟙_ C ⟶ X) : 𝟙_ D ⟶ F.obj X :=
  Functor.LaxMonoidal.ε F ≫ F.map η

private theorem rightInsertion_transport {X : C} (η : 𝟙_ C ⟶ X) :
    F.map ((ρ_ X).inv ≫ (𝟙 X ⊗ₘ η)) ≫ Functor.OplaxMonoidal.δ F X X =
      (ρ_ (F.obj X)).inv ≫ (𝟙 (F.obj X) ⊗ₘ primitivePoint F η) := by
  rw [id_tensorHom, id_tensorHom, F.map_comp, Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← whiskerLeft_comp]
  rfl

private theorem leftInsertion_transport {X : C} (η : 𝟙_ C ⟶ X) :
    F.map ((λ_ X).inv ≫ (η ⊗ₘ 𝟙 X)) ≫ Functor.OplaxMonoidal.δ F X X =
      (λ_ (F.obj X)).inv ≫ (primitivePoint F η ⊗ₘ 𝟙 (F.obj X)) := by
  rw [tensorHom_id, tensorHom_id, F.map_comp, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, ← comp_whiskerRight]
  rfl

/-- An additive strong monoidal functor sends the primitive equation to the
target primitive equation after its actual inverse tensor comparison. -/
theorem primitiveEquation_transport (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    F.map (primitiveEquation X η) ≫ Functor.OplaxMonoidal.δ F X X =
      primitiveEquation (F.obj X) (primitivePoint F η) := by
  simp only [primitiveEquation, Functor.map_sub, Functor.map_add,
    Preadditive.sub_comp, Preadditive.add_comp]
  rw [rightInsertion_transport F η, leftInsertion_transport F η]
  rfl

variable [HasKernels C] [HasKernels D]

/-- The primitive kernel associated to the categorical primitive equation. -/
def primitives (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) : C :=
  kernel (primitiveEquation X η)

/-- The primitive comparison map is obtained by actual native kernel descent
from the image of the source primitive inclusion. No kernel-preservation premise
is needed to define this map. -/
def primitiveComparison (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    F.obj (primitives X η) ⟶ primitives (F.obj X) (primitivePoint F η) := by
  let i : primitives X η ⟶ X := kernel.ι (primitiveEquation X η)
  have hi : i ≫ primitiveEquation X η = 0 := kernel.condition (primitiveEquation X η)
  change F.obj (primitives X η) ⟶ kernel (primitiveEquation (F.obj X) (primitivePoint F η))
  refine kernel.lift (primitiveEquation (F.obj X) (primitivePoint F η)) (F.map i) ?_
  have h : F.map i ≫ F.map (primitiveEquation X η) = 0 := by
    calc
      _ = F.map (i ≫ primitiveEquation X η) := (F.map_comp i (primitiveEquation X η)).symm
      _ = 0 := by rw [hi, F.map_zero]
  rw [← primitiveEquation_transport F X η, ← Category.assoc, h, zero_comp]

/-- The native primitive comparison followed by target inclusion is the image
of the source primitive inclusion. -/
@[reassoc (attr := simp)]
theorem primitiveComparison_ι (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) :
    primitiveComparison F X η ≫ kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (primitiveEquation X η)) := by
  unfold primitiveComparison
  exact kernel.lift_ι _ _ _

/-- Kernel preservation at the source primitive equation gives the primitive
comparison isomorphism through native kernel preservation and postcomposition
by the actual tensor-comparison isomorphism. -/
def primitiveIso (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    F.obj (primitives X η) ≅ primitives (F.obj X) (primitivePoint F η) :=
  PreservesKernel.iso F (primitiveEquation X η) ≪≫
    (kernelCompMono (F.map (primitiveEquation X η)) (Functor.OplaxMonoidal.δ F X X)).symm ≪≫
      kernelIsoOfEq (primitiveEquation_transport F X η)

/-- The forward primitive isomorphism is the already defined native comparison map. -/
theorem primitiveIso_hom (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    (primitiveIso F X η).hom = primitiveComparison F X η := by
  let i : primitives X η ⟶ X := kernel.ι (primitiveEquation X η)
  let j : primitives (F.obj X) (primitivePoint F η) ⟶ F.obj X :=
    kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η))
  haveI : Mono j := by
    change Mono (kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η)))
    infer_instance
  have hc : primitiveComparison F X η ≫ j = F.map i := primitiveComparison_ι F X η
  have hIso : (primitiveIso F X η).hom ≫ j = F.map i := by
    change (PreservesKernel.iso F (primitiveEquation X η) ≪≫
        (kernelCompMono (F.map (primitiveEquation X η)) (Functor.OplaxMonoidal.δ F X X)).symm ≪≫
          kernelIsoOfEq (primitiveEquation_transport F X η)).hom ≫
        kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η)) =
      F.map (kernel.ι (primitiveEquation X η))
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [kernelIsoOfEq_hom_comp_ι]
    have hk :
        (kernelCompMono (F.map (primitiveEquation X η)) (Functor.OplaxMonoidal.δ F X X)).inv ≫
          kernel.ι (F.map (primitiveEquation X η) ≫ Functor.OplaxMonoidal.δ F X X) =
        kernel.ι (F.map (primitiveEquation X η)) := by
      change kernel.lift _ (kernel.ι (F.map (primitiveEquation X η))) _ ≫ kernel.ι _ = _
      exact kernel.lift_ι _ _ _
    rw [hk, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact (cancel_mono j).mp (hIso.trans hc.symm)

/-- The primitive comparison is invertible when the functor preserves precisely
the kernel of the selected source primitive equation. -/
theorem primitiveComparison_isIso (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)
    [PreservesLimit (parallelPair (primitiveEquation X η) 0) F] :
    IsIso (primitiveComparison F X η) := by
  rw [← primitiveIso_hom F X η]
  infer_instance

/-- A point-preserving comonoid map induces the canonical map between primitive kernels. -/
def primitivesMap {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') : primitives X η ⟶ primitives Y η' :=
  kernel.map (primitiveEquation X η) (primitiveEquation Y η') f (f ⊗ₘ f)
    (primitiveEquation_naturality η η' f hη)

/-- Primitive maps retain the original underlying map after primitive inclusion. -/
@[reassoc (attr := simp)]
theorem primitivesMap_ι {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    primitivesMap η η' f hη ≫ kernel.ι (primitiveEquation Y η') =
      kernel.ι (primitiveEquation X η) ≫ f := kernel.lift_ι _ _ _

/-- The transported chosen point is natural for a map preserving the source points. -/
theorem primitivePoint_naturality {X Y : C}
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (hη : η ≫ f = η') :
    primitivePoint F η ≫ F.map f = primitivePoint F η' := by
  rw [primitivePoint, primitivePoint, Category.assoc, ← F.map_comp, hη]

/-- The native comparison is natural for comonoid maps preserving the chosen points,
without a kernel-preservation hypothesis on the comparison. -/
@[reassoc]
theorem primitiveComparison_naturality {X Y : C} [ComonObj X] [ComonObj Y]
    (η : 𝟙_ C ⟶ X) (η' : 𝟙_ C ⟶ Y) (f : X ⟶ Y) [IsComonHom f]
    (hη : η ≫ f = η') :
    F.map (primitivesMap η η' f hη) ≫ primitiveComparison F Y η' =
      primitiveComparison F X η ≫
        primitivesMap (primitivePoint F η) (primitivePoint F η') (F.map f)
          (primitivePoint_naturality F η η' f hη) := by
  let iX : primitives X η ⟶ X := kernel.ι (primitiveEquation X η)
  let iY : primitives Y η' ⟶ Y := kernel.ι (primitiveEquation Y η')
  let jX : primitives (F.obj X) (primitivePoint F η) ⟶ F.obj X :=
    kernel.ι (primitiveEquation (F.obj X) (primitivePoint F η))
  let jY : primitives (F.obj Y) (primitivePoint F η') ⟶ F.obj Y :=
    kernel.ι (primitiveEquation (F.obj Y) (primitivePoint F η'))
  let a : primitives X η ⟶ primitives Y η' := primitivesMap η η' f hη
  let b : primitives (F.obj X) (primitivePoint F η) ⟶
      primitives (F.obj Y) (primitivePoint F η') :=
    primitivesMap (primitivePoint F η) (primitivePoint F η') (F.map f)
      (primitivePoint_naturality F η η' f hη)
  have ha : a ≫ iY = iX ≫ f := primitivesMap_ι η η' f hη
  have hb : b ≫ jY = jX ≫ F.map f :=
    primitivesMap_ι (primitivePoint F η) (primitivePoint F η') (F.map f)
      (primitivePoint_naturality F η η' f hη)
  have hX : primitiveComparison F X η ≫ jX = F.map iX := primitiveComparison_ι F X η
  have hY : primitiveComparison F Y η' ≫ jY = F.map iY := primitiveComparison_ι F Y η'
  haveI : Mono jY := by
    change Mono (kernel.ι (primitiveEquation (F.obj Y) (primitivePoint F η')))
    infer_instance
  change F.map a ≫ primitiveComparison F Y η' = primitiveComparison F X η ≫ b
  apply (cancel_mono jY).mp
  simp only [Category.assoc]
  rw [hY, ← F.map_comp a iY, ha, F.map_comp iX f, hb, ← Category.assoc, hX]

end CategoryTheory.ComonObj
