/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelRow

/-!
# Actual lifts and coefficient defect maps of projective presentations

Projectivity lifts an original object map through the target presentation
epimorphism. Native kernel mapping then gives the actual morphism of kernel
rows. Applying an additive coefficient functor gives a map on the kernels
of the mapped kernel inclusions. These kernels measure the possible loss
of monicity, while the original kernel comparison remains the native map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X Y : C} (P : ProjectivePresentation X) (Q : ProjectivePresentation Y)
  (f : X ⟶ Y)

/-- Native projectivity constructs a lift of the original map between presentation objects. -/
def presentationLift : P.p ⟶ Q.p := Projective.factorThru (P.f ≫ f) Q.f

/-- The chosen lift retains the actual original map after the presentation epimorphism. -/
@[reassoc (attr := simp)]
lemma presentationLift_comp : presentationLift P Q f ≫ Q.f = P.f ≫ f :=
  Projective.factorThru_comp _ _

/-- Native kernel mapping gives the relation map of the actual chosen presentation lift. -/
def presentationRelationMap : kernel P.f ⟶ kernel Q.f :=
  kernel.map P.f Q.f (presentationLift P Q f) f (presentationLift_comp P Q f).symm

/-- The relation map is characterized by the two actual kernel inclusions. -/
@[reassoc (attr := simp)]
lemma presentationRelationMap_inclusion :
    presentationRelationMap P Q f ≫ kernel.ι Q.f = kernel.ι P.f ≫ presentationLift P Q f :=
  kernel.lift_ι _ _ _

/-- The actual lift and native relation map form a morphism of presentation kernel rows. -/
def presentationRowMap :
    ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f where
  τ₁ := presentationRelationMap P Q f
  τ₂ := presentationLift P Q f
  τ₃ := f
  comm₁₂ := presentationRelationMap_inclusion P Q f
  comm₂₃ := presentationLift_comp P Q f

/-- The base component of the constructed row map is the original object map. -/
@[simp]
lemma presentationRowMap_τ₃ : (presentationRowMap P Q f).τ₃ = f := rfl

variable (F : C ⥤ D) [F.Additive]

/-- The native coefficient kernel comparison commutes with the actual presentation row map. -/
@[reassoc]
lemma kernelComparison_presentation_naturality :
    kernelComparison P.f F ≫
      kernel.map (F.map P.f) (F.map Q.f) (F.map (presentationLift P Q f)) (F.map f)
        (by rw [← Functor.map_comp, ← presentationLift_comp, Functor.map_comp]) =
      F.map (presentationRelationMap P Q f) ≫ kernelComparison Q.f F := by
  apply (cancel_mono (kernel.ι (F.map Q.f))).mp
  simp only [Category.assoc, kernel.lift_ι, kernelComparison_comp_ι]
  calc
    _ = (kernelComparison P.f F ≫ kernel.ι (F.map P.f)) ≫
        F.map (presentationLift P Q f) := (Category.assoc _ _ _).symm
    _ = F.map (kernel.ι P.f) ≫ F.map (presentationLift P Q f) :=
      congrArg (fun u => u ≫ F.map (presentationLift P Q f))
        (kernelComparison_comp_ι P.f F)
    _ = F.map (kernel.ι P.f ≫ presentationLift P Q f) :=
      (F.map_comp _ _).symm
    _ = F.map (presentationRelationMap P Q f ≫ kernel.ι Q.f) :=
      congrArg F.map (presentationRelationMap_inclusion P Q f).symm
    _ = F.map (presentationRelationMap P Q f) ≫ F.map (kernel.ι Q.f) :=
      F.map_comp _ _

variable {P Q}

/-- A specified native kernel-row morphism induces the actual mapped-inclusion kernel map. -/
def leftDefectMap
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f) :
    kernel (F.map (kernel.ι P.f)) ⟶ kernel (F.map (kernel.ι Q.f)) :=
  by
    let a : kernel P.f ⟶ kernel Q.f := α.τ₁
    let b : P.p ⟶ Q.p := α.τ₂
    have hrow : kernel.ι P.f ≫ b = a ≫ kernel.ι Q.f := α.comm₁₂.symm
    have hmap : F.map (kernel.ι P.f) ≫ F.map b =
        F.map a ≫ F.map (kernel.ι Q.f) :=
      (F.map_comp (kernel.ι P.f) b).symm.trans
        ((congrArg F.map hrow).trans (F.map_comp a (kernel.ι Q.f)))
    exact kernel.map (F.map (kernel.ι P.f)) (F.map (kernel.ι Q.f))
      (F.map a) (F.map b) hmap

/-- The mapped-inclusion kernel map retains the original mapped relation component. -/
@[reassoc (attr := simp)]
lemma leftDefectMap_inclusion
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f) :
    leftDefectMap F α ≫ kernel.ι (F.map (kernel.ι Q.f)) =
      kernel.ι (F.map (kernel.ι P.f)) ≫ F.map α.τ₁ := by
  let a : kernel P.f ⟶ kernel Q.f := α.τ₁
  change leftDefectMap F α ≫ kernel.ι (F.map (kernel.ι Q.f)) =
    kernel.ι (F.map (kernel.ι P.f)) ≫ F.map a
  exact kernel.lift_ι _ _ _

/-- The actual native identity row map induces the identity coefficient defect map. -/
@[simp]
lemma leftDefectMap_id :
    leftDefectMap F (𝟙 (ShortComplex.kernelSequence P.f)) =
      𝟙 (kernel (F.map (kernel.ι P.f))) := by
  have hid : (𝟙 (ShortComplex.kernelSequence P.f)).τ₁ = 𝟙 (kernel P.f) := rfl
  have hmap : F.map (𝟙 (ShortComplex.kernelSequence P.f)).τ₁ =
      𝟙 (F.obj (kernel P.f)) := (congrArg F.map hid).trans (F.map_id _)
  apply (cancel_mono (kernel.ι (F.map (kernel.ι P.f)))).mp
  rw [leftDefectMap_inclusion]
  calc
    _ = kernel.ι (F.map (kernel.ι P.f)) ≫ 𝟙 (F.obj (kernel P.f)) :=
      congrArg (fun u : F.obj (kernel P.f) ⟶ F.obj (kernel P.f) =>
        kernel.ι (F.map (kernel.ι P.f)) ≫ u) hmap
    _ = kernel.ι (F.map (kernel.ι P.f)) := Category.comp_id _
    _ = _ := (Category.id_comp _).symm

variable {Z : C} {T : ProjectivePresentation Z}

/-- Native composition of specified row maps gives composition of the actual defect maps. -/
@[reassoc]
lemma leftDefectMap_comp
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence T.f) :
    leftDefectMap F (α ≫ β) = leftDefectMap F α ≫ leftDefectMap F β := by
  let a : kernel P.f ⟶ kernel Q.f := α.τ₁
  let b : kernel Q.f ⟶ kernel T.f := β.τ₁
  have hrow : (α ≫ β).τ₁ = a ≫ b := rfl
  have hmap : F.map (α ≫ β).τ₁ = F.map a ≫ F.map b :=
    (congrArg F.map hrow).trans (F.map_comp a b)
  have hα : leftDefectMap F α ≫ kernel.ι (F.map (kernel.ι Q.f)) =
      kernel.ι (F.map (kernel.ι P.f)) ≫ F.map a := leftDefectMap_inclusion F α
  have hβ : leftDefectMap F β ≫ kernel.ι (F.map (kernel.ι T.f)) =
      kernel.ι (F.map (kernel.ι Q.f)) ≫ F.map b := leftDefectMap_inclusion F β
  apply (cancel_mono (kernel.ι (F.map (kernel.ι T.f)))).mp
  calc
    _ = kernel.ι (F.map (kernel.ι P.f)) ≫ F.map (α ≫ β).τ₁ :=
      leftDefectMap_inclusion F (α ≫ β)
    _ = kernel.ι (F.map (kernel.ι P.f)) ≫ (F.map a ≫ F.map b) :=
      congrArg (fun u : F.obj (kernel P.f) ⟶ F.obj (kernel T.f) =>
        kernel.ι (F.map (kernel.ι P.f)) ≫ u) hmap
    _ = (kernel.ι (F.map (kernel.ι P.f)) ≫ F.map a) ≫ F.map b :=
      (Category.assoc _ _ _).symm
    _ = (leftDefectMap F α ≫ kernel.ι (F.map (kernel.ι Q.f))) ≫ F.map b :=
      congrArg (fun u => u ≫ F.map b) hα.symm
    _ = leftDefectMap F α ≫ (kernel.ι (F.map (kernel.ι Q.f)) ≫ F.map b) :=
      Category.assoc _ _ _
    _ = leftDefectMap F α ≫ (leftDefectMap F β ≫ kernel.ι (F.map (kernel.ι T.f))) :=
      congrArg (fun u => leftDefectMap F α ≫ u) hβ.symm
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory.ProjectivePresentation
