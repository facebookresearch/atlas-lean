/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.CoordinateProduct

/-!
# Multiplication by the characteristic on finite group schemes

Over a commutative ring `R` of prime characteristic `p`, suppose `F : X ⟶ X⁽ᵖ⁾` and
`V : X⁽ᵖ⁾ ⟶ X` are natural in the finite locally free commutative group scheme `X`. Suppose
`F` projects to absolute Frobenius and the Cartier dual of `V` equals `F` on the dual under base
change. Then `F` followed by `V` is multiplication by `p` on the original group scheme:
on its coordinate Hopf algebra the Verschiebung pullback followed by the Frobenius pullback
is the convolution `p`-th power of the identity.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite WithConv
open FiniteLocallyFreeBicommutativeHopfAlgCat FiniteLocallyFreeCommAffineGroupSchemeCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
open scoped CategoryTheory.MonObj

private theorem recoverProduct {H C : Type*} [Category H] [Category C] (E : Hᵒᵖ ⥤ C) [E.Full]
    (B : H ⥤ H) (P : C ⥤ C) (t : B.op ⋙ E ≅ E ⋙ P) (F : 𝟭 C ⟶ P) (V : P ⟶ 𝟭 C)
    (A : H) (n : A ⟶ A) (h : coordV E B P t V A ≫ coordF E B P t F A = n) :
    F.app (E.obj (op A)) ≫ V.app (E.obj (op A)) = E.map n.op := by
  rw [← h, op_comp, E.map_comp, coordV_eq, coordF_eq, Category.assoc,
    t.inv_hom_id_app_assoc]

private theorem transportPower {S : Scheme} {X Y : Grp (Over S)} (i : X ≅ Y) (f : X ⟶ X)
    (g : Y ⟶ Y) (h : f ≫ i.hom = i.hom ≫ g) (p : ℕ) (hg : g.hom.hom = (𝟙 Y.X) ^ p) :
    f.hom.hom = (𝟙 X.X) ^ p := by
  let j := (Grp.forget _).mapIso i
  have hc : f.hom.hom ≫ j.hom = j.hom ≫ g.hom.hom := congrArg (Grp.forget _).map h
  apply (cancel_mono j.hom).mp
  refine hc.trans ((congrArg (j.hom ≫ ·) hg).trans ?_)
  change i.hom.hom.hom ≫ (𝟙 Y.X) ^ p = ((𝟙 X.X) ^ p) ≫ i.hom.hom.hom
  rw [MonObj.comp_pow, MonObj.pow_comp, Category.comp_id, Category.id_comp]

variable {R : Type} [CommRing R] (p : ℕ)

private theorem specPower (A : Hopf R) :
    (groupSpecMap R (hopfPower p A)).hom.hom = (𝟙 (groupSpec R A).X) ^ p := by
  let e := Spec.mapMulEquiv (R := R) (S := A) (T := A)
  let i := toConv (AlgHom.id R A)
  have hi : e i = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
  have h := map_pow e i p
  rw [hi] at h
  exact (congrArg e (BialgHom.toAlgHom_convPow (toConv (BialgHom.id R A)) p)).trans h

variable [Fact p.Prime] [CharP R p]

/-- Relative Frobenius followed by its Cartier-normalized transpose is multiplication by `p`
on every finite locally free commutative group scheme. -/
theorem finiteProduct (σ : R →+* R) (hs : ∀ r, σ r = r ^ p)
    (F : 𝟭 (Groups R) ⟶ endPull σ) (V : endPull σ ⟶ 𝟭 (Groups R))
    (hF : RelativeOver p (Spec.map (CommRingCat.ofHom σ)) F)
    (hV : ∀ X : Groups R, (cartierDualFunctor R).map (V.app X).op =
      F.app (cartierDual R X) ≫ (endDual σ).hom.app (op X)) (X : Groups R) :
    ((F ≫ V).app X).hom.hom.hom.hom = (𝟙 X.obj.obj.X) ^ p := by
  let E := (geom R).functor
  let A := ((geom R).inverse.obj X).unop
  let Y := E.obj (op A)
  let m := F ≫ V
  let k := (geom R).counitIso.app X
  have h := recoverProduct E (endExtend σ) (endPull σ) (endRealized σ) F V A (hopfPower p A)
    (coordinateProduct p σ hs F V hF hV A)
  have hy : ((m.app Y).hom.hom).hom.hom = (𝟙 Y.obj.obj.X) ^ p := by
    let j := (functorCompιIso R).app (op A)
    have ht := (functorCompιIso R).hom.naturality (hopfPower p A).op
    apply transportPower j (m.app Y).hom.hom (groupSpecMap R (hopfPower p A)) _ p (specPower p A)
    exact (congrArg (fun z : Y ⟶ Y => (rawGrp R).map z ≫ j.hom) h).trans ht
  apply transportPower ((rawGrp R).mapIso k.symm) (m.app X).hom.hom (m.app Y).hom.hom _ p hy
  exact congrArg (rawGrp R).map (m.naturality k.inv).symm

end MathlibExt.CartierFV
