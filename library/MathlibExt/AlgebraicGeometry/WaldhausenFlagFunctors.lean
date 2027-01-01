/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenRowDiagonal

/-!
# Functors on the simplicial set of exact flags

A functor between abelian categories which sends exact flags with objects in `P` to exact flags with
objects in `Q` induces a map between the simplicial sets of these flags. Suppose that `P` and `Q`
are stable under isomorphisms. A natural transformation between two such functors which is an
isomorphism on the objects of `P` gives a simplicial homotopy. Hence the map induced by such a
functor `T` realizes to a homotopy equivalence if there are a functor `J` which sends exact flags
with objects in `Q` to exact flags with objects in `P` and natural transformations from the identity
to `T ⋙ J` and from `J ⋙ T` to the identity which are isomorphisms on the objects of `P` and of `Q`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MonoidalCategory CartesianMonoidalCategory

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  {P : ObjectProperty C} {Q : ObjectProperty D}

variable (P Q) in
/-- The functor `T` sends the exact flags with objects in `P` to exact flags with objects in
`Q`. -/
def PreservesFlags (T : C ⥤ D) : Prop :=
  ∀ (k : ℕ) (A : Arrow (Fin (k + 1)) ⥤ C), IsSFlag P k A → IsSFlag Q k (A ⋙ T)

/-- An exact functor which sends the objects of `P` to objects of `Q` sends exact flags with objects
in `P` to exact flags with objects in `Q`. -/
lemma preservesFlags_of_exact (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hF : ∀ x, P x → Q (F.obj x)) : PreservesFlags P Q F :=
  fun k A hA => ((mapLevel P Q F hF k).obj ⟨A, hA⟩).property

/-- The map between the simplicial sets of exact flags given by a functor which sends the exact
flags with objects in `P` to exact flags with objects in `Q`. -/
def mapFlags (T : C ⥤ D) (hT : PreservesFlags P Q T) : flagObjects P ⟶ flagObjects Q where
  app k := ↾fun (A : SLevel P k.unop.len) => ⟨A.obj ⋙ T, hT _ _ A.property⟩
  naturality _ _ _ := rfl

/-- The homotopy given by a natural transformation which is an isomorphism on the objects of
`P`. -/
private def mapFlagsHomotopy {T₀ T₁ : C ⥤ D} (h₀ : PreservesFlags P Q T₀) (τ : T₀ ⟶ T₁)
    (hτ : ∀ X, P X → IsIso (τ.app X)) (hQ : ∀ {X Y : D}, (X ≅ Y) → Q X → Q Y) :
    flagObjects P ⊗ Δ[1] ⟶ flagObjects Q where
  app k := ↾fun (x : SLevel P k.unop.len × (Δ[1] : SSet).obj k) =>
    ⟨mix (Functor.whiskerLeft x.1.obj τ)
      (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
      (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right)), by
      have := isIso_fromSource (Functor.whiskerLeft x.1.obj τ)
        (fun a => (SSet.stdSimplex.objEquiv x.2).toOrderHom a.right)
        (fun f => (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone (leOfHom f.right))
        fun a _ => hτ _ (x.1.property.1 a)
      exact (h₀ _ _ x.1.property).of_iso hQ (asIso (fromSource _ _ _))⟩
  naturality _ _ _ := rfl

/-- Let `τ` be a natural transformation between two functors which send the exact flags with objects
in `P` to exact flags with objects in `Q`, and suppose that `τ` is an isomorphism on the objects of
`P`. The map between the simplicial sets of exact flags given by the first functor realizes to a
homotopy equivalence if and only if the one given by the second functor does. -/
private lemma realizationEquiv_mapFlags_iff {T₀ T₁ : C ⥤ D} (h₀ : PreservesFlags P Q T₀)
    (h₁ : PreservesFlags P Q T₁) (τ : T₀ ⟶ T₁) (hτ : ∀ X, P X → IsIso (τ.app X))
    (hQ : ∀ {X Y : D}, (X ≅ Y) → Q X → Q Y) :
    SSet.RealizationEquiv (mapFlags T₀ h₀) ↔ SSet.RealizationEquiv (mapFlags T₁ h₁) :=
  SSet.RealizationEquiv.end_iff (mapFlagsHomotopy h₀ τ hτ hQ)

/-- **Equivalences on exact flags.** Let `T : C ⥤ D` and `J : D ⥤ C` be functors which send the
exact flags with objects in `P` to exact flags with objects in `Q` and conversely, and let
`η : 𝟭 C ⟶ T ⋙ J` and `ε : J ⋙ T ⟶ 𝟭 D` be natural transformations which are isomorphisms on the
objects of `P` and of `Q`. If `P` and `Q` are stable under isomorphisms, then the map between the
simplicial sets of exact flags given by `T` realizes to a homotopy equivalence. -/
theorem realizationEquiv_mapFlags {T : C ⥤ D} {J : D ⥤ C} (hT : PreservesFlags P Q T)
    (hJ : PreservesFlags Q P J) (hP : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)
    (hQ : ∀ {X Y : D}, (X ≅ Y) → Q X → Q Y) (η : 𝟭 C ⟶ T ⋙ J) (ε : J ⋙ T ⟶ 𝟭 D)
    (hη : ∀ X, P X → IsIso (η.app X)) (hε : ∀ Y, Q Y → IsIso (ε.app Y)) :
    SSet.RealizationEquiv (mapFlags T hT) := by
  have h₁ : SSet.RealizationEquiv (mapFlags T hT ≫ mapFlags J hJ) :=
    (realizationEquiv_mapFlags_iff (T₀ := 𝟭 C) (T₁ := T ⋙ J) (fun _ _ hA => hA)
      (fun k A hA => hJ k _ (hT k A hA)) η hη hP).mp (.of_isIso (𝟙 _))
  have h₂ : SSet.RealizationEquiv (mapFlags J hJ ≫ mapFlags T hT) :=
    (realizationEquiv_mapFlags_iff (T₀ := J ⋙ T) (T₁ := 𝟭 D) (fun k A hA => hT k _ (hJ k A hA))
      (fun _ _ hA => hA) ε hε hQ).mpr (.of_isIso (𝟙 _))
  exact .of_two_of_six h₂ h₁

/-- Let `F` be an exact functor which sends the objects of `P` to objects of `Q`, where `P` and `Q`
are stable under isomorphisms. The maps `rowMap` from the diagonals of the S-constructions to the
simplicial sets of exact flags are compatible with the maps given by `F`. -/
lemma rowMap_mapFlags (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (hF : ∀ x, P x → Q (F.obj x))
    (hP : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) (hQ : ∀ {X Y : D}, (X ≅ Y) → Q X → Q Y) :
    rowMap hP ≫ mapFlags F (preservesFlags_of_exact F hF) = mapDiagonal P Q F hF ≫ rowMap hQ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun V => ?_)
  refine ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.ext (fun a => rfl) ?_)
  intro a b f
  refine (F.map_comp _ _).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal
