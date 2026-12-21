/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import MathlibExt.CategoryTheory.Sites.ConnectedSieve

/-!
# Connected components of sheaves on a locally connected site

On a site with connected covering sieve categories, the literal constant presheaf defines a
sheaf. Its left adjoint, the connected-components functor, is computed by taking the colimit
of the underlying presheaf. The unit places each section into its colimit, and the counit
collapses all copies of the constant value using the identity cocone. When sheafification is
given, the same adjunction can be transported to the sheafified constant functor.

The underlying-presheaf colimit is defined for any topology as soon as the colimits exist.
It preserves finite products if the opposite of the site is sifted and small in the value
universe.

## References

* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, vol. 2, Clarendon Press
  (2002), §C3.3, “Locally connected morphisms”, for the components adjunction over sets.
* P. T. Johnstone, *Remarks on Punctual Local Connectedness*, Theory Appl. Categ. 25 (2011),
  §1, for the connected-cover condition, and the proof of Proposition 1.3, (iii) ⇒ (i), for
  constant-presheaf descent and the colimit calculation.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

namespace Sheaf

/-- On a locally connected site, the constant presheaf itself defines a sheaf. -/
@[implicit_reducible]
def constantOfConnectedCovers [J.IsLocallyConnectedSite] : Type w ⥤ Sheaf J (Type w) where
  obj A := ⟨(Functor.const Cᵒᵖ).obj A, isSheaf_const_obj J A⟩
  map f := ⟨(Functor.const Cᵒᵖ).map f⟩
  map_id A := Sheaf.hom_ext ((Functor.const Cᵒᵖ).map_id A)
  map_comp f g := Sheaf.hom_ext ((Functor.const Cᵒᵖ).map_comp f g)

/-- Take the colimit of the underlying presheaf of a sheaf. This construction only requires
colimits of shape `Cᵒᵖ` in the value universe, and works for any topology. -/
@[implicit_reducible]
noncomputable def colimUnderlyingPresheaf [HasColimitsOfShape Cᵒᵖ (Type w)] :
    Sheaf J (Type w) ⥤ Type w :=
  sheafToPresheaf J (Type w) ⋙ colim

/-- On a site with connected covering sieve categories, taking the colimit of the underlying
presheaf computes the connected components: it is left adjoint to the constant-sheaf functor. -/
noncomputable abbrev π₀ [HasColimitsOfShape Cᵒᵖ (Type w)] [J.IsLocallyConnectedSite] :
    Sheaf J (Type w) ⥤ Type w :=
  colimUnderlyingPresheaf J

section Adjunction

variable [HasColimitsOfShape Cᵒᵖ (Type w)] [J.IsLocallyConnectedSite]

/-- Connected components are left adjoint to the literal constant-sheaf functor. -/
noncomputable def π₀Adj : π₀.{u, v, w} J ⊣ constantOfConnectedCovers J :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F A ↦ (colimConstAdj.homEquiv F.obj A).trans
        (Sheaf.homEquiv (X := F) (Y := (constantOfConnectedCovers J).obj A)).symm
      homEquiv_naturality_left_symm := fun f g ↦
        colimConstAdj.homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun f g ↦
        Sheaf.hom_ext (colimConstAdj.homEquiv_naturality_right f g) }

/-- The forward hom map evaluates a map out of the colimit on each section via the colimit
inclusion. -/
theorem π₀Adj_homEquiv_app (F : Sheaf J (Type w)) (A : Type w)
    (f : (π₀ J).obj F ⟶ A) (X : Cᵒᵖ) :
    ((π₀Adj J).homEquiv F A f).hom.app X = colimit.ι F.obj X ≫ f := by
  rw [π₀Adj, Adjunction.mkOfHomEquiv_homEquiv]
  change (colimConstAdj.homEquiv F.obj A f).app X = _
  rfl

/-- The inverse hom map descends the cocone given by the components of the sheaf morphism. -/
theorem π₀Adj_homEquiv_symm (F : Sheaf J (Type w)) (A : Type w)
    (g : F ⟶ (constantOfConnectedCovers J).obj A) :
    ((π₀Adj J).homEquiv F A).symm g = colimit.desc F.obj ⟨A, g.hom⟩ := by
  rw [π₀Adj, Adjunction.mkOfHomEquiv_homEquiv]
  change (colimConstAdj.homEquiv F.obj A).symm g.hom = _
  rw [colimConstAdj, Adjunction.mk'_homEquiv]
  rfl

/-- The unit on sections is the colimit inclusion. -/
@[simp]
theorem π₀Adj_unit_app_app (F : Sheaf J (Type w)) (X : Cᵒᵖ) :
    ((π₀Adj J).unit.app F).hom.app X = colimit.ι F.obj X := by
  rw [← Adjunction.homEquiv_id, π₀Adj_homEquiv_app]
  exact Category.comp_id (colimit.ι F.obj X)

/-- The counit is the colimit descent of the constant diagram's identity cocone. -/
theorem π₀Adj_counit_app (A : Type w) :
    (π₀Adj J).counit.app A = colimit.desc ((Functor.const Cᵒᵖ).obj A) ⟨A, 𝟙 _⟩ := by
  rw [← Adjunction.homEquiv_symm_id, π₀Adj_homEquiv_symm]
  rfl

end Adjunction

/-- On a locally connected site, the literal and sheafified constant functors are naturally
isomorphic. The forward map is the sheafification unit on the constant presheaf. -/
noncomputable def constantOfConnectedCoversIso [J.IsLocallyConnectedSite]
    [HasWeakSheafify J (Type w)] : constantOfConnectedCovers J ≅ constantSheaf J (Type w) :=
  NatIso.ofComponents
    (fun A ↦ (fullyFaithfulSheafToPresheaf J (Type w)).preimageIso
      (isoSheafify J (isSheaf_const_obj J A)))
    (fun f ↦ Sheaf.hom_ext (toSheafify_naturality J ((Functor.const Cᵒᵖ).map f)))

/-- On each constant presheaf, the comparison to the sheafified constant functor is the
actual sheafification unit. -/
@[simp]
theorem constantOfConnectedCoversIso_hom_app [J.IsLocallyConnectedSite]
    [HasWeakSheafify J (Type w)] (A : Type w) :
    ((constantOfConnectedCoversIso J).hom.app A).hom =
      toSheafify J ((Functor.const Cᵒᵖ).obj A) := rfl

/-- Connected components are also left adjoint to the sheafified constant functor, when
sheafification exists. -/
noncomputable def π₀ConstantSheafAdj [J.IsLocallyConnectedSite]
    [HasColimitsOfShape Cᵒᵖ (Type w)] [HasWeakSheafify J (Type w)] :
    π₀ J ⊣ constantSheaf J (Type w) :=
  (π₀Adj J).ofNatIsoRight (constantOfConnectedCoversIso J)

/-- For a sifted opposite site category, the underlying-presheaf colimit preserves finite products
for any topology. The value universe `max u v w` contains both the objects and arrows of the site,
so the required colimits exist. -/
instance colimUnderlyingPresheaf_preservesFiniteProducts [IsSifted Cᵒᵖ] :
    PreservesFiniteProducts (colimUnderlyingPresheaf.{u, v, max u v w} J) := by
  let e : Cᵒᵖ ≌ AsSmall.{max u v w} Cᵒᵖ := AsSmall.equiv
  let : IsSifted (AsSmall.{max u v w} Cᵒᵖ) := IsSifted.isSifted_of_equiv e.symm
  let pre : (Cᵒᵖ ⥤ Type (max u v w)) ⥤ (AsSmall.{max u v w} Cᵒᵖ ⥤ Type (max u v w)) :=
    (Functor.whiskeringLeft _ _ _).obj e.inverse
  have : PreservesFiniteProducts pre := by
    dsimp only [pre]
    infer_instance
  have : PreservesFiniteProducts
      (pre ⋙ (colim : (AsSmall.{max u v w} Cᵒᵖ ⥤ Type (max u v w)) ⥤ Type (max u v w))) :=
    inferInstance
  have : PreservesFiniteProducts (colim : (Cᵒᵖ ⥤ Type (max u v w)) ⥤ Type (max u v w)) :=
    ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (Functor.Final.colimIso e.inverse)⟩
  exact comp_preservesFiniteProducts (sheafToPresheaf J _) colim

end Sheaf

end CategoryTheory
