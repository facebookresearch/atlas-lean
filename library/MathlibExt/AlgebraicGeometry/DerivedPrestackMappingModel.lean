/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.CofibrantHomotopyInverse
public import MathlibExt.AlgebraicGeometry.DerivedPrestackMapping.AffineHomotopy
public import MathlibExt.AlgebraicGeometry.DerivedPrestackMapping.InjectiveKan

/-!
# The derived mapping prestack

Given a functorial cofibrant algebra replacement `Q`, derived prestacks `X` and `F`, and
an injectively fibrant replacement `R` of `F.functor`, the fixed mapping family has Kan
values and sends weak algebra equivalences to weak equivalences of simplicial sets. Its
value at `A` is the enriched mapping space from `affineMapping k Q A ⊗ X.functor` to `R.model`.

## References

* [T. Pantev, B. Toën, M. Vaquié and G. Vezzosi, *Shifted symplectic structures*
  (arXiv:1111.3209v4, conventions and §2.1)][PTVVShiftedSymplectic] (not read; unverified).
* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*
  (arXiv:math/0503269v5, §§2.1 and 3.1)][ToenVaquieModuliDG] (not read; unverified).
-/

public noncomputable section

universe u

open CategoryTheory ContinuousMap
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping

private theorem raw_weak {k : Type u} [CommRing k] (X T : Prestack k) {A B : SAlg k}
    (f : A ⟶ B) (hf : AlgebraWeakEquivalence f)
    (hA : IsAlgebraCofibrant A) (hB : IsAlgebraCofibrant B) :
    WeakEquivalence ((AffineFamily.raw X T).map f) := by
  obtain ⟨g, hg, ⟨H⟩⟩ := MappingPath.right_inverse_up_to_homotopy f hf hB
  obtain ⟨h, _, ⟨K⟩⟩ := MappingPath.right_inverse_up_to_homotopy g hg hA
  let G := AffineFamily.raw X T ⋙ SSet.toTop
  have h₁ := AffineFamily.realizes H X T
  have h₂ := AffineFamily.realizes K X T
  change (G.map (g ≫ f)).hom.Homotopic (G.map (𝟙 B)).hom at h₁
  change (G.map (h ≫ g)).hom.Homotopic (G.map (𝟙 A)).hom at h₂
  rw [G.map_comp, G.map_id, TopCat.hom_comp] at h₁ h₂
  let F := (G.map f).hom
  let U := (G.map g).hom
  let V := (G.map h).hom
  have hr : (F.comp U).Homotopic (id _) := h₁
  have hl : (U.comp V).Homotopic (id _) := h₂
  have he : V.Homotopic F := (hr.comp (.refl V)).symm.trans ((Homotopic.refl F).comp hl)
  exact IsWeakHomotopyEquivalence.ofEquiv (X := G.obj A) (Y := G.obj B)
    ⟨F, U, ((Homotopic.refl U).comp he.symm).trans hl, hr⟩

/-- Establish the derived-prestack laws of the fixed native mapping functor. -/
@[nolint defsWithUnderscore]
def derived_mapping_prestack (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (X F : DerivedPrestack.{u, u + 1} k)
    (R : FibrantReplacement F.functor) : MappingPrestackModel k Q X F R where
  prestack := {
    functor := mappingPrestackFunctor k Q X.functor F.functor R
    kan := fun A => mapping_kan ((affineTimes k Q X.functor).obj (.op A)) R.model R.fibrant
    map_weak := fun {A B} f hf => raw_weak X.functor R.model (Q.functor.map f)
      (replacement_map_weak Q f hf) (Q.cofibrant A) (Q.cofibrant B) }
  functor_eq := rfl
