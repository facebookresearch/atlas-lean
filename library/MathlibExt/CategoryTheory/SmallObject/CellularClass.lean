/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.SmallObject.Basic
public import MathlibExt.CategoryTheory.SmallObject.Image
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms

/-!
# Cellular morphisms and functors preserving colimits

Small families of monomorphisms of a Grothendieck abelian category permit the small object argument
(`hasSmallObjectArgument_ofHoms`), and a functor that preserves small colimits sends the generated
left class of morphisms into every stable class that contains the images of the generators
(`llp_rlp_le_inverseImage`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.CellularClass

universe w v u v' u'

open MorphismProperty

section Small

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- **Small object argument for monomorphisms.** In a Grothendieck abelian category, every family of
monomorphisms indexed by a small type permits the small object argument. -/
theorem hasSmallObjectArgument_ofHoms {ι : Type w} {A B : ι → C} (f : ∀ i, A i ⟶ B i)
    [∀ i, Mono (f i)] : HasSmallObjectArgument.{w} (ofHoms f) := by
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{w}
    (Σ i, Shrink.{w} (Subobject (A i)))
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  have hle : ofHoms f ≤ monomorphisms C := by
    rintro _ _ _ ⟨i⟩
    exact inferInstanceAs (Mono (f i))
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A' B' X Y} i hi g hf := by
        let hf' : (monomorphisms C).TransfiniteCompositionOfShape κ.ord.ToType g :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              simp only [ofHoms_homFamily] at this
              have h1 : (coproducts.{w} (ofHoms f)).pushouts ≤ monomorphisms C := by
                rw [pushouts_le_iff, coproducts_le_iff]
                exact hle
              exact h1 _ this }
        have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
        apply IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ)
        obtain ⟨i⟩ := hi
        exact hκ.of_injective (fun S => ⟨i, equivShrink _ S⟩) fun S S' h => by
          simpa using h }⟩

end Small

section Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (I : MorphismProperty C)
  [HasSmallObjectArgument.{w} I] (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F]
  (W : MorphismProperty D) [W.IsStableUnderCobaseChange] [W.IsStableUnderRetracts]
  [IsStableUnderCoproducts.{w} W] [IsStableUnderTransfiniteComposition.{w} W]

-- Colimit preserving functors carry cellular morphisms into stable classes.
theorem llp_rlp_le_inverseImage (h : I ≤ W.inverseImage F) : I.rlp.llp ≤ W.inverseImage F := by
  obtain ⟨κ, _, _, _⟩ := HasSmallObjectArgument.exists_cardinal (I := I)
  have : PreservesWellOrderContinuousOfShape κ.ord.ToType F := ⟨fun _ _ => inferInstance⟩
  exact rlp_llp_le_inverseImage_of_cardinal_closure I W F κ h

end Functor

end MathlibExt.CellularClass
