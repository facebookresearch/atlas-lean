/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Logic.Small.Basic

/-!
# Small selections from arbitrary sheaf families

For sheaves valued in `Type s` on an arbitrary site, a family `p i : U i ⟶ X` with an
arbitrary index type has a selection indexed by a type in `Type s`, whenever `Subobject X` is
small in `s`. The selected family consists of original domains and original arrows, one for each
image subobject of the original family, and the two families have the same images. If the
original family is jointly epic (in particular, effective epimorphic) and the selected domains
have a coproduct, the induced map from that coproduct to `X` is an epimorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory

universe s t v u

/-- In a category `D` with pullbacks and a subobject classifier, if `D` is
locally small in `s`, then `Subobject X` is small in `s` for every object `X`. -/
theorem smallSubobjectOfClassifier
    {D : Type u} [Category.{v} D] [HasPullbacks D]
    [HasSubobjectClassifier D] [LocallySmall.{s} D] (X : D) :
    Small.{s} (Subobject X) := by
  let c : Subobject.Classifier D := HasSubobjectClassifier.exists_classifier.some
  let e : (X ⟶ c.Ω) ≃ Subobject X := c.representableBy.homEquiv
  exact small_of_injective e.symm.injective

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {I : Type t} {X : Sheaf J (Type s)}

/-- On an arbitrary site, for `p i : U i ⟶ X` between sheaves valued in
`Type s`, a selection consists of a type `Index : Type s`, a map
`select : Index → I`, and a map `index : I → Index` such that every `p i`
and `p (select (index i))` have equal image subobjects of `X`. The selected
family retains the original domains, and `I` has no size bound. -/
structure SheafImageRangeSelection
    (U : I → Sheaf J (Type s)) (p : (i : I) → U i ⟶ X) where
  Index : Type s
  select : Index → I
  index : I → Index
  image_eq : ∀ i : I,
    Subobject.mk (Sheaf.imageι (p i)) =
      Subobject.mk (Sheaf.imageι (p (select (index i))))

/-- If `Subobject X` is small in `s` for a sheaf `X : Sheaf J (Type s)`, select
one original arrow for each image subobject of `p i : U i ⟶ X`, with a
selection index in `Type s` and no bound on the original index `I`. -/
def sheafImageRangeSelection
    (U : I → Sheaf J (Type s)) (p : (i : I) → U i ⟶ X)
    [Small.{s} (Subobject X)] : SheafImageRangeSelection U p := by
  let image : I → Subobject X := fun i ↦ Subobject.mk (Sheaf.imageι (p i))
  let R := {a : Subobject X // a ∈ Set.range image}
  let K := Shrink.{s} R
  let q : K → R := (equivShrink R).symm
  let select : K → I := fun k ↦ Classical.choose (q k).property
  let index : I → K := fun i ↦ (equivShrink R) ⟨image i, ⟨i, rfl⟩⟩
  refine ⟨K, select, index, ?_⟩
  intro i
  have hselect : image (select (index i)) = (q (index i)).val :=
    Classical.choose_spec (q (index i)).property
  have hindex : (q (index i)).val = image i :=
    congrArg Subtype.val ((equivShrink R).symm_apply_apply ⟨image i, ⟨i, rfl⟩⟩)
  exact (hselect.trans hindex).symm

namespace SheafImageRangeSelection

variable {U : I → Sheaf J (Type s)} {p : (i : I) → U i ⟶ X}
variable (S : SheafImageRangeSelection U p)

/-- On an arbitrary site, a selection's family has the original domains
`U (S.select k)`. -/
def objects : S.Index → Sheaf J (Type s) := fun k ↦ U (S.select k)

/-- A selection's arrows are the original arrows `p (S.select k)`, with their original
domains rather than image domains. -/
def arrows : (k : S.Index) → S.objects k ⟶ X := fun k ↦ p (S.select k)

/-- The selected and original families have equal ranges of image subobjects of `X`. -/
theorem image_range :
    Set.range (fun k : S.Index ↦ Subobject.mk (Sheaf.imageι (S.arrows k))) =
      Set.range (fun i : I ↦ Subobject.mk (Sheaf.imageι (p i))) := by
  ext a
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨S.select k, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨S.index i, (S.image_eq i).symm⟩

/-- For each original index `i`, the image of `p i` is isomorphic to the image of the selected
arrow `S.arrows (S.index i)`; both isomorphism directions commute with the inclusions into `X`. -/
def imageIso (i : I) :
    Sheaf.image (p i) ≅ Sheaf.image (S.arrows (S.index i)) :=
  Subobject.isoOfMkEqMk (Sheaf.imageι (p i))
    (Sheaf.imageι (S.arrows (S.index i))) (S.image_eq i)

/-- The forward image-domain isomorphism commutes with the inclusions into `X`. -/
theorem imageIso_hom_comp (i : I) :
    (S.imageIso i).hom ≫ Sheaf.imageι (S.arrows (S.index i)) = Sheaf.imageι (p i) := by
  exact Subobject.ofMkLEMk_comp (S.image_eq i).le

/-- The inverse image-domain isomorphism commutes with the inclusions into `X`. -/
theorem imageIso_inv_comp (i : I) :
    (S.imageIso i).inv ≫ Sheaf.imageι (p i) = Sheaf.imageι (S.arrows (S.index i)) := by
  exact Subobject.ofMkLEMk_comp (S.image_eq i).ge

/-- If the original family is jointly epic (maps out of `X` agreeing after every `p i` are
equal), then so is the selected family `S.arrows`. The original index has no size bound. -/
theorem hom_ext
    (hjoint : ∀ (Z : Sheaf J (Type s)) (f g : X ⟶ Z),
      (∀ i : I, p i ≫ f = p i ≫ g) → f = g)
    {Z : Sheaf J (Type s)} (f g : X ⟶ Z)
    (hfg : ∀ k : S.Index, S.arrows k ≫ f = S.arrows k ≫ g) : f = g := by
  apply hjoint Z f g
  intro i
  have hselected :
      Sheaf.imageι (S.arrows (S.index i)) ≫ f =
        Sheaf.imageι (S.arrows (S.index i)) ≫ g := by
    apply (cancel_epi (Sheaf.toImage (S.arrows (S.index i)))).1
    simpa only [← Category.assoc, Sheaf.toImage_ι] using hfg (S.index i)
  have himage : Sheaf.imageι (p i) ≫ f = Sheaf.imageι (p i) ≫ g := by
    simpa only [← Category.assoc, imageIso_hom_comp] using
      congrArg (fun h ↦ (S.imageIso i).hom ≫ h) hselected
  simpa only [← Category.assoc, Sheaf.toImage_ι] using
    congrArg (fun h ↦ Sheaf.toImage (p i) ≫ h) himage

/-- If the original family is jointly epic and the selected domains
`S.objects` have a coproduct, the induced map `Sigma.desc S.arrows` from that
selected coproduct to `X` is an epimorphism. The original index has no size bound. -/
theorem epi_sigmaDesc [HasCoproduct S.objects]
    (hjoint : ∀ (Z : Sheaf J (Type s)) (f g : X ⟶ Z),
      (∀ i : I, p i ≫ f = p i ≫ g) → f = g) :
    Epi (Sigma.desc S.arrows) := by
  constructor
  intro Z f g hfg
  apply S.hom_ext hjoint f g
  intro k
  simpa only [← Category.assoc, Sigma.ι_comp_desc] using
    congrArg (fun h ↦ Sigma.ι S.objects k ≫ h) hfg

/-- If the original family is effective epimorphic and the selected domains
have a coproduct, the induced map `Sigma.desc S.arrows` from that coproduct to
`X` is an epimorphism. No smallness is required of the original index. -/
theorem epi_sigmaDesc_of_effectiveEpiFamily
    [EffectiveEpiFamily U p] [HasCoproduct S.objects] :
    Epi (Sigma.desc S.arrows) :=
  S.epi_sigmaDesc (fun _ f g h ↦ EffectiveEpiFamily.hom_ext U p f g h)

end SheafImageRangeSelection

end CategoryTheory
