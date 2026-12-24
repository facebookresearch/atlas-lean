/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Pullbacks of Hopf spectra

Given a homomorphism of commutative rings `R → S`, extending scalars sends a finite projective
bicommutative Hopf algebra `H` to `S ⊗[R] H`. Its Hopf spectrum is naturally isomorphic, as a
group scheme over `Spec S`, to the pullback of the Hopf spectrum of `H`. Projection to the
original spectrum is induced by `h ↦ 1 ⊗ h`.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open scoped TensorProduct CategoryTheory.Obj

/-- The finite projective bicommutative coordinate Hopf algebras over `R`. -/
abbrev Hopf (R : Type) [CommRing R] := FiniteLocallyFreeBicommutativeHopfAlgCat R
/-- The corresponding finite locally free commutative group schemes over the affine base. -/
abbrev Groups (R : Type) [CommRing R] := FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension on finite projective bicommutative Hopf algebras. -/
def extendHopf : Hopf R ⥤ Hopf S where
  obj H := FiniteLocallyFreeBicommutativeHopfAlgCat.of S (S ⊗[R] H)
  map f := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
    (Bialgebra.TensorProduct.map (BialgHom.id S S)
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f)))
  map_id H := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s h => rfl
  map_comp f g := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s h => rfl

/-- The structural map of the base change of affine schemes. -/
abbrev baseSpecMap := Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The group object underlying the spectrum of a finite Hopf algebra. -/
abbrev groupSpec (H : Hopf R) := (hopfSpec (.of R)).obj (op H.obj)

/-- The isomorphism of group schemes identifying a base-changed Hopf spectrum. -/
def pullSpecIso (H : Hopf R) :
    (Over.pullback (baseSpecMap R S)).mapGrp.obj (groupSpec R H) ≅
      groupSpec S ((extendHopf R S).obj H) := by
  let e := pullbackSymmetry .. ≪≫ pullbackSpecIso' R S H
  have h : IsMonHom ((e.asOver (Spec (.of S))).hom) :=
    inferInstanceAs (IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' R S H).hom.asOver
      (Spec (.of S))))
  exact Grp.mkIso (e.asOver (Spec (.of S))) h.one_hom h.mul_hom

/-- Morphisms of Hopf spectra reverse the maps on coordinate algebras. -/
abbrev groupSpecMap {H K : Hopf R} (f : H ⟶ K) : groupSpec R K ⟶ groupSpec R H :=
  (hopfSpec (.of R)).map f.hom.op

/-- Projection to the original Hopf spectrum corresponds to inclusion of its coordinate algebra. -/
theorem pullSpecIso_inv_fst (H : Hopf R) :
    (pullSpecIso R S H).inv.hom.hom.left ≫ pullback.fst (groupSpec R H).X.hom (baseSpecMap R S) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).toRingHom) := by
  change ((pullbackSpecIso R S H).inv ≫ (pullbackSymmetry _ _).inv) ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R H))) (baseSpecMap R S) = _
  rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
  exact pullbackSpecIso_inv_snd R S H

private theorem pullExt {X Y : Scheme} (s : Y ⟶ X) (A : Over X) (T : Over Y)
    (f g : T ⟶ (Over.pullback s).obj A)
    (h : f.left ≫ pullback.fst A.hom s = g.left ≫ pullback.fst A.hom s) : f = g :=
  Over.OverMorphism.ext (pullback.hom_ext h ((Over.w f).trans (Over.w g).symm))

private theorem baseSquare {X Y : Scheme} (s : Y ⟶ X) {A B : Over X} {T U : Over Y}
    (f : A ⟶ B) (g : T ⟶ U) (i : T ⟶ (Over.pullback s).obj A) (j : U ⟶ (Over.pullback s).obj B)
    (a : T.left ⟶ A.left) (b : U.left ⟶ B.left)
    (hi : i.left ≫ pullback.fst A.hom s = a) (hj : j.left ≫ pullback.fst B.hom s = b)
    (w : g.left ≫ b = a ≫ f.left) : g ≫ j = i ≫ (Over.pullback s).map f := by
  apply pullExt s B T
  calc
    _ = g.left ≫ b := (Category.assoc _ _ _).trans (congrArg (g.left ≫ ·) hj)
    _ = a ≫ f.left := w
    _ = _ := by
      simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst]
      rw [← Category.assoc, hi]

/-- The comparison of group schemes commutes with the scalar extension of every Hopf map. -/
theorem pullSpecIso_inv_natural {H K : Hopf R} (f : H ⟶ K) :
    groupSpecMap S ((extendHopf R S).map f) ≫ (pullSpecIso R S H).inv =
      (pullSpecIso R S K).inv ≫
        (Over.pullback (baseSpecMap R S)).mapGrp.map (groupSpecMap R f) := by
  apply Grp.hom_ext
  refine baseSquare (baseSpecMap R S) (groupSpecMap R f).hom.hom
    (groupSpecMap S ((extendHopf R S).map f)).hom.hom (pullSpecIso R S K).inv.hom.hom
    (pullSpecIso R S H).inv.hom.hom _ _ (pullSpecIso_inv_fst R S K) (pullSpecIso_inv_fst R S H) ?_
  let v := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f
  let t := Bialgebra.TensorProduct.map (BialgHom.id S S) v
  let i (A : Hopf R) := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  change Spec.map (CommRingCat.ofHom t.toAlgHom.toRingHom) ≫ Spec.map (i H) =
    Spec.map (i K) ≫ Spec.map (CommRingCat.ofHom v.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

end MathlibExt.CartierFV
