/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.ParametrizedHomotopy
public import MathlibExt.AlgebraicGeometry.DerivedPrestackMapping

/-!
# Homotopies in the affine argument of a mapping family

For prestacks `X` and `T`, the unreplaced mapping family sends an algebra `A` to the
mapping space from the product of its lifted affine functor with `X` into `T`. Algebra
maps joined by an interval homotopy induce homotopic maps on realizations of these spaces.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.DerivedPrestackMapping.AffineFamily

open CategoryTheory MonoidalCategory SimplexCategory Opposite SSet SimplicialCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open scoped Simplicial

variable {k : Type u} [CommRing k]

private abbrev yon (A : SAlg k) : Prestack k := (sHomFunctor (SAlg k)).obj (op A) ⋙ liftSimplicial

/-- The mapping-family functor before precomposition with the algebra replacement. -/
abbrev raw (X T : Prestack k) : SAlg k ⥤ SSet.{u + 1} :=
  (opOpEquivalence (SAlg k)).inverse ⋙
    (sHomFunctor (SAlg k) ⋙ (Functor.whiskeringRight _ _ _).obj liftSimplicial ⋙
      tensorRight X).op ⋙
    (mappingBifunctor k).flip.obj T

variable {A B : SAlg k} {f g : A ⟶ B}
private def atTime (H : MappingPath.Homotopy f g) (m : SimplexCategoryᵒᵖ) (t : MappingPath.Time m) :
    (sHom A B).obj m :=
  ((Functor.functorHomEquiv A B Δ[1]).symm H.toHomObj).app m (SSet.stdSimplex.objEquiv.symm t)

private def familyMap (H : MappingPath.Homotopy f g) (X : Prestack k) :
    Functor.HomObj ((toSimplicial k).obj (yon B ⊗ X)) ((toSimplicial k).obj (yon A ⊗ X))
      (Δ[1] : SSet.{u + 1}) where
  app n t := {
    app _ := ↾fun z =>
      (ULift.up ((atTime H n (SSet.stdSimplex.objEquiv t)).comp z.1.down), z.2)
    naturality _ _ _ := rfl }
  naturality _ _ := rfl

private def mappingHomotopy (H : MappingPath.Homotopy f g) (X T : Prestack k) :
    (raw X T).obj A ⊗ Δ[1] ⟶ (raw X T).obj B where
  app n := ↾fun z => (((Functor.functorHomEquiv _ _ _).symm (familyMap H X)).app n z.2).comp z.1
  naturality _ _ _ := rfl

private lemma atTime_end (H : MappingPath.Homotopy f g) (n : SimplexCategoryᵒᵖ) (v : Fin 2)
    (h : A ⟶ B) (he : ∀ m, H.app m (SSet.stdSimplex.objEquiv.symm (MappingPath.endpoint m v)) =
      h.app m) :
    atTime H n (MappingPath.endpoint n v) = Functor.HomObj.ofNatTrans h := by
  apply Functor.functorHom_ext
  intro m φ
  exact he m

private theorem endpoint_eq (H : MappingPath.Homotopy f g) (X T : Prestack k) (v : Fin 2)
    (h : A ⟶ B) (he : ∀ m, H.app m (SSet.stdSimplex.objEquiv.symm (MappingPath.endpoint m v)) =
      h.app m)
    (s : (raw X T).obj A ⟶ (raw X T).obj A ⊗ Δ[1])
    (hs : ∀ n z, s.app n z = (z, SSet.stdSimplex.objEquiv.symm (MappingPath.endpoint n v))) :
    s ≫ mappingHomotopy H X T = (raw X T).map h := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  change (mappingHomotopy H X T).app n (s.app n z) = _
  rw [hs]
  apply Functor.functorHom_ext
  intro m θ
  apply NatTrans.ext
  funext C
  apply ConcreteCategory.hom_ext
  intro y
  change (z.app m θ).app C
      (ULift.up ((atTime H m (MappingPath.endpoint m v)).comp y.1.down), y.2) = _
  rw [atTime_end H m v h he]
  rfl

/-- Homotopic algebra maps induce homotopic maps of realized mapping spaces. -/
theorem realizes {f g : A ⟶ B} (H : MappingPath.Homotopy f g) (X T : Prestack k) :
    (SSet.toTop.map ((raw X T).map f)).hom.Homotopic (SSet.toTop.map ((raw X T).map g)).hom := by
  apply SSet.Realization.realizingHomotopic _ _ (mappingHomotopy H X T)
  · exact endpoint_eq H X T 0 f H.zero _ (fun _ _ => rfl)
  · exact endpoint_eq H X T 1 g H.one _ (fun _ _ => rfl)

end MathlibExt.AlgebraicGeometry.DerivedPrestackMapping.AffineFamily
