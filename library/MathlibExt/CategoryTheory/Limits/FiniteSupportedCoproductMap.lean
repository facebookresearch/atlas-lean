/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.FiniteSupportedCoproduct
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Transport of coproducts with finite support

For a zero-preserving functor it suffices to preserve the specified finite diagram.

An additive functor preserves finite coproducts and zero objects. A family
whose nonzero terms lie in a specified finite support therefore has its
original coproduct preserved by that functor. The comparison is the
canonical coproduct comparison; its legs are the functor images of the
original injections.

Only additivity is used. No preservation of general infinite coproducts,
exactness of the functor, or supplied comparison isomorphism is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD w

namespace CategoryTheory.Limits

section PreservingDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
variable {J : Type w} (X : J → C) (N : ℕ) (e : Fin N → J) (he : Function.Injective e)
variable [HasCoproduct (fun i : Fin N => X (e i))]
variable [PreservesColimit (Discrete.functor (fun i : Fin N => X (e i))) F]

include he in
/-- Preserving the chosen finite diagram makes the image of the actual support cofan colimiting. -/
def finiteSupportedCoproductMappedIsColimit_of_preservesColimit
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    IsColimit (Cofan.mk (F.obj (∐ (fun i : Fin N => X (e i))))
      (fun j => F.map (finiteSupportedCoproductInjection X N e j)) :
        Cofan (fun j => F.obj (X j))) := by
  let hT := isColimitOfHasCoproductOfPreservesColimit F (fun i : Fin N => X (e i))
  refine Cofan.IsColimit.mk _
    (fun s => Cofan.IsColimit.desc hT (fun i => s.inj (e i))) ?_ ?_
  · intro s j
    by_cases hj : ∃ i : Fin N, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [finiteSupportedCoproductInjection_image X N e he] using
        Cofan.IsColimit.fac hT (fun i => s.inj (e i)) i
    · exact (F.map_isZero (hX j (by simpa using hj))).eq_of_src _ _
  · intro s f hf
    apply Cofan.IsColimit.hom_ext hT
    intro i
    have hi := hf (e i)
    have hd := Cofan.IsColimit.fac hT (fun i => s.inj (e i)) i
    simpa [finiteSupportedCoproductInjection_image X N e he] using hi.trans hd.symm

include he in
/-- The selected finite diagram and vanishing outside its image suffice for preservation. -/
def preservesCoproductOfFiniteSupport_of_preservesColimit
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    PreservesColimit (Discrete.functor X) F := by
  refine preservesColimit_of_preserves_colimit_cocone
    (finiteSupportedCoproductIsColimit X N e he hX) ?_
  change IsColimit (F.mapCocone
    (Cofan.mk (∐ (fun i : Fin N => X (e i))) (finiteSupportedCoproductInjection X N e)))
  exact (isColimitMapCoconeCofanMkEquiv F X (P := ∐ (fun i : Fin N => X (e i)))
    (finiteSupportedCoproductInjection X N e)).symm
      (finiteSupportedCoproductMappedIsColimit_of_preservesColimit F X N e he hX)

end PreservingDiagram

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {J : Type w} (X : J → C) (N : ℕ) (e : Fin N → J) (he : Function.Injective e)
variable [HasCoproduct (fun i : Fin N => X (e i))]

include he in
/-- **The image of the original finite-support cofan is colimiting.**
The point is $F$ of the original finite coproduct, and every leg is $F$ of
its actual original injection. Supported legs use finite coproduct
preservation; unsupported legs use the original zero-object hypothesis.

Source: derived here.
-/
def finiteSupportedCoproductMappedIsColimit
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    IsColimit (Cofan.mk (F.obj (∐ (fun i : Fin N => X (e i))))
      (fun j => F.map (finiteSupportedCoproductInjection X N e j)) :
        Cofan (fun j => F.obj (X j))) :=
  finiteSupportedCoproductMappedIsColimit_of_preservesColimit F X N e he hX

include he in
/-- **Existence of the mapped full coproduct.** The mapped original
finite-support cofan itself is a colimit, so its point supplies the
coproduct of the full image family.

Source: derived here.
-/
def hasMappedCoproductOfFiniteSupport
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    HasCoproduct (fun j => F.obj (X j)) :=
  HasColimit.mk ⟨Cofan.mk (F.obj (∐ (fun i : Fin N => X (e i))))
    (fun j => F.map (finiteSupportedCoproductInjection X N e j)),
    finiteSupportedCoproductMappedIsColimit F X N e he hX⟩

include he in
/-- **Preservation of the actual supported coproduct.** A single
colimiting original cofan and its colimiting image prove preservation of
the full family diagram. This is earned from its finite support.

Source: derived here.
-/
def preservesCoproductOfFiniteSupport
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    PreservesColimit (Discrete.functor X) F :=
  preservesCoproductOfFiniteSupport_of_preservesColimit F X N e he hX

include he in
/-- **Invertibility of the original comparison.** Given any existing
chosen coproducts of the original and image families, their canonical
comparison is an isomorphism because finite support earns preservation.

Source: derived here.
-/
lemma sigmaComparison_isIso_of_finiteSupport [HasCoproduct X]
    [HasCoproduct (fun j => F.obj (X j))]
    (hX : ∀ j : J, (∀ i : Fin N, e i ≠ j) → IsZero (X j)) :
    IsIso (sigmaComparison F X) := by
  letI : PreservesColimit (Discrete.functor X) F :=
    preservesCoproductOfFiniteSupport F X N e he hX
  infer_instance

end CategoryTheory.Limits
