/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Covering families under sheaf Yoneda

For a subcanonical topology, if arrows `π i : U i ⟶ X` generate a covering sieve of `X`, their
images under universe-raised sheaf Yoneda form an effective epimorphic family. The index universe
is arbitrary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v w t

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]
  (J : GrothendieckTopology C) [J.Subcanonical]
  {ι : Type t} (U : ι → C) {X : C} (π : (i : ι) → U i ⟶ X)

/-- On a subcanonical site, let maps `e i : y(U i) ⟶ W` satisfy
`g₁ ≫ e i = g₂ ≫ e j` whenever `g₁ ≫ y(π i) = g₂ ≫ y(π j)`. Then the elements
`uliftYonedaEquiv (e i)` of `W` form a compatible family for the arrows `π i`.
Here `y(-)` is universe-raised sheaf Yoneda. -/
theorem uliftYonedaCover_compatible
    (W : Sheaf J (Type (max v w)))
    (e : (i : ι) → J.uliftYoneda.{w}.obj (U i) ⟶ W)
    (he : ∀ {Z : Sheaf J (Type (max v w))} (i j : ι)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i))
      (g₂ : Z ⟶ J.uliftYoneda.obj (U j)),
      g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j) →
        g₁ ≫ e i = g₂ ≫ e j) :
    Presieve.Arrows.Compatible W.obj π
      (fun i ↦ J.uliftYonedaEquiv (e i)) := by
  intro i j Z g₁ g₂ hg
  have hmap :
      J.uliftYoneda.map g₁ ≫ J.uliftYoneda.map (π i) =
        J.uliftYoneda.map g₂ ≫ J.uliftYoneda.map (π j) := by
    rw [← J.uliftYoneda.map_comp, ← J.uliftYoneda.map_comp, hg]
  have h := he i j (J.uliftYoneda.map g₁) (J.uliftYoneda.map g₂) hmap
  calc
    W.obj.map g₁.op (J.uliftYonedaEquiv (e i)) =
        J.uliftYonedaEquiv (J.uliftYoneda.map g₁ ≫ e i) :=
      J.uliftYonedaEquiv_naturality (e i) g₁
    _ = J.uliftYonedaEquiv (J.uliftYoneda.map g₂ ≫ e j) := congrArg _ h
    _ = W.obj.map g₂.op (J.uliftYonedaEquiv (e j)) :=
      (J.uliftYonedaEquiv_naturality (e j) g₂).symm

/-- On a subcanonical site, if the arrows `U i ⟶ X` generate a `J`-covering
sieve, a compatible family of maps from the represented sheaves `y(U i)` to
`W : Sheaf J (Type (max v w))` glues to a section of `W` over `X`. Compatibility
means `g₁ ≫ e i = g₂ ≫ e j` whenever `g₁ ≫ y(π i) = g₂ ≫ y(π j)`.
The index universe is arbitrary; no sheafification hypothesis is required. -/
noncomputable def uliftYonedaCoverGlue
    (hπ : Sieve.ofArrows U π ∈ J X)
    (W : Sheaf J (Type (max v w)))
    (e : (i : ι) → J.uliftYoneda.{w}.obj (U i) ⟶ W)
    (he : ∀ {Z : Sheaf J (Type (max v w))} (i j : ι)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i))
      (g₂ : Z ⟶ J.uliftYoneda.obj (U j)),
      g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j) →
        g₁ ≫ e i = g₂ ≫ e j) :
    W.obj.obj (op X) :=
  ((Presieve.isSheafFor_arrows_iff W.obj π).mp
    ((Presieve.isSheafFor_iff_generate _).2
      (W.property.isSheafFor (Sieve.ofArrows U π) hπ))
    (fun i ↦ J.uliftYonedaEquiv (e i))
    (uliftYonedaCover_compatible J U π W e he)).choose

/-- The section glued from a compatible family on a generating cover of `X`
restricts along each original covering arrow to its prescribed local element. -/
theorem uliftYonedaCoverGlue_restrict
    (hπ : Sieve.ofArrows U π ∈ J X)
    (W : Sheaf J (Type (max v w)))
    (e : (i : ι) → J.uliftYoneda.{w}.obj (U i) ⟶ W)
    (he : ∀ {Z : Sheaf J (Type (max v w))} (i j : ι)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i))
      (g₂ : Z ⟶ J.uliftYoneda.obj (U j)),
      g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j) →
        g₁ ≫ e i = g₂ ≫ e j)
    (i : ι) :
    W.obj.map (π i).op (uliftYonedaCoverGlue J U π hπ W e he) =
      J.uliftYonedaEquiv (e i) :=
  ((Presieve.isSheafFor_arrows_iff W.obj π).mp
    ((Presieve.isSheafFor_iff_generate _).2
      (W.property.isSheafFor (Sieve.ofArrows U π) hπ))
    (fun i ↦ J.uliftYonedaEquiv (e i))
    (uliftYonedaCover_compatible J U π W e he)).choose_spec.1 i

/-- For a compatible represented family whose arrows generate a covering sieve
of `X`, the glued section is unique with its prescribed local restrictions. -/
theorem uliftYonedaCoverGlue_unique
    (hπ : Sieve.ofArrows U π ∈ J X)
    (W : Sheaf J (Type (max v w)))
    (e : (i : ι) → J.uliftYoneda.{w}.obj (U i) ⟶ W)
    (he : ∀ {Z : Sheaf J (Type (max v w))} (i j : ι)
      (g₁ : Z ⟶ J.uliftYoneda.obj (U i))
      (g₂ : Z ⟶ J.uliftYoneda.obj (U j)),
      g₁ ≫ J.uliftYoneda.map (π i) = g₂ ≫ J.uliftYoneda.map (π j) →
        g₁ ≫ e i = g₂ ≫ e j)
    (z : W.obj.obj (op X))
    (hz : ∀ i, W.obj.map (π i).op z =
      J.uliftYonedaEquiv (e i)) :
    z = uliftYonedaCoverGlue J U π hπ W e he :=
  ((Presieve.isSheafFor_arrows_iff W.obj π).mp
    ((Presieve.isSheafFor_iff_generate _).2
      (W.property.isSheafFor (Sieve.ofArrows U π) hπ))
    (fun i ↦ J.uliftYonedaEquiv (e i))
    (uliftYonedaCover_compatible J U π W e he)).choose_spec.2 z hz

/-- If the original arrows generate a `J`-covering sieve on a subcanonical site,
their sheaf-Yoneda maps carry an effective-family structure, with descent given
by the actual compatible-family gluing. -/
noncomputable def uliftYonedaCoverEffectiveEpiFamilyStruct
    (hπ : Sieve.ofArrows U π ∈ J X) :
    EffectiveEpiFamilyStruct
      (fun i ↦ J.uliftYoneda.{w}.obj (U i))
      (fun i ↦ J.uliftYoneda.map (π i)) where
  desc e he := J.uliftYonedaEquiv.symm
    (uliftYonedaCoverGlue J U π hπ _ e he)
  fac e he i := by
    apply J.uliftYonedaEquiv.injective
    rw [← J.uliftYonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact uliftYonedaCoverGlue_restrict J U π hπ _ e he i
  uniq e he m hm := by
    apply J.uliftYonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change J.uliftYonedaEquiv m = uliftYonedaCoverGlue J U π hπ _ e he
    apply uliftYonedaCoverGlue_unique J U π hπ _ e he
    intro i
    calc
      _ = J.uliftYonedaEquiv (J.uliftYoneda.map (π i) ≫ m) :=
        J.uliftYonedaEquiv_naturality m (π i)
      _ = J.uliftYonedaEquiv (e i) := congrArg _ (hm i)
      _ = J.uliftYonedaEquiv (e i) := rfl

/-- On a subcanonical site, if arrows `π i : U i ⟶ X` generate a `J`-covering
sieve, their images under universe-raised sheaf Yoneda form an effective
epimorphic family. The index universe is arbitrary. -/
theorem effectiveEpiFamily_uliftYoneda_of_mem
    (hπ : Sieve.ofArrows U π ∈ J X) :
    EffectiveEpiFamily
      (fun i ↦ J.uliftYoneda.{w}.obj (U i))
      (fun i ↦ J.uliftYoneda.map (π i)) :=
  ⟨⟨uliftYonedaCoverEffectiveEpiFamilyStruct J U π hπ⟩⟩

end CategoryTheory.GrothendieckTopology
