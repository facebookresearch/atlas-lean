/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.PullbackRows

/-!
# Coherent maps of actual presentation pullbacks

Two specified kernel-row morphisms with the same original object component
give the native map between the common pullbacks. Its projection laws,
identity and composition are the original pullback laws. The second
relation component also gives the actual morphism of pulled short exact
rows. No compatibility of chosen projective lifts is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} {P Q : ProjectivePresentation X} {P' Q' : ProjectivePresentation Y}

/-- The native common-pullback map of two actual rows with the same base component. -/
def pullbackMap
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) : pullbackObject P Q ⟶ pullbackObject P' Q' :=
  pullback.map P.f Q.f P'.f Q'.f α.τ₂ β.τ₂ α.τ₃ α.comm₂₃.symm
    (by rw [hbase]; exact β.comm₂₃.symm)

/-- The common-pullback map retains the first original middle component. -/
@[reassoc (attr := simp)] lemma pullbackMap_fst
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    pullbackMap α β hbase ≫ pullback.fst P'.f Q'.f =
      pullback.fst P.f Q.f ≫ α.τ₂ := by
  exact pullback.lift_fst _ _ _

/-- The same map retains the second original middle component. -/
@[reassoc (attr := simp)] lemma pullbackMap_snd
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    pullbackMap α β hbase ≫ pullback.snd P'.f Q'.f =
      pullback.snd P.f Q.f ≫ β.τ₂ := by
  exact pullback.lift_snd _ _ _

/-- Identity original row maps give the identity common-pullback map. -/
@[simp] lemma pullbackMap_id :
    pullbackMap (𝟙 (ShortComplex.kernelSequence P.f))
      (𝟙 (ShortComplex.kernelSequence Q.f)) rfl = 𝟙 (pullbackObject P Q) := by
  apply pullback.hom_ext <;>
    simp only [pullbackMap_fst, pullbackMap_snd, ShortComplex.id_τ₂,
      Category.id_comp, Category.comp_id]

variable {Z : C} {P'' Q'' : ProjectivePresentation Z}

/-- Composition uses the actual composed row maps, with no new choice of projective lifts. -/
@[reassoc] lemma pullbackMap_comp
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃)
    (α' : ShortComplex.kernelSequence P'.f ⟶ ShortComplex.kernelSequence P''.f)
    (β' : ShortComplex.kernelSequence Q'.f ⟶ ShortComplex.kernelSequence Q''.f)
    (hbase' : α'.τ₃ = β'.τ₃) :
    pullbackMap (α ≫ α') (β ≫ β')
        (by simp only [ShortComplex.comp_τ₃]; rw [hbase, hbase']) =
      pullbackMap α β hbase ≫ pullbackMap α' β' hbase' := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullbackMap_fst, pullbackMap_snd,
      pullbackMap_fst_assoc, pullbackMap_snd_assoc, ShortComplex.comp_τ₂]

/-- Actual relation and middle components define the morphism of the pulled kernel rows. -/
def pullbackRowMap
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) : pullbackRow P Q ⟶ pullbackRow P' Q' where
  τ₁ := β.τ₁
  τ₂ := pullbackMap α β hbase
  τ₃ := α.τ₂
  comm₁₂ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackMap_fst, pullbackRow_f_fst,
        pullbackRow_f_fst_assoc, zero_comp, comp_zero]
    · simp only [Category.assoc, pullbackMap_snd, pullbackRow_f_snd,
        pullbackRow_f_snd_assoc]
      exact β.comm₁₂
  comm₂₃ := pullbackMap_fst α β hbase

/-- The pulled-row relation component is the actual original second relation map. -/
@[simp] lemma pullbackRowMap_τ₁
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) : (pullbackRowMap α β hbase).τ₁ = β.τ₁ := rfl

/-- The last pulled-row component is the actual first presentation-object morphism. -/
@[simp] lemma pullbackRowMap_τ₃
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) : (pullbackRowMap α β hbase).τ₃ = α.τ₂ := rfl

end CategoryTheory.ProjectivePresentation.StableKernel
