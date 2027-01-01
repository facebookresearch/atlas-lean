/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.FiniteChange

/-!
# Projection from a scalar-extended Hopf spectrum

Let `R → S` be a homomorphism of commutative rings, `H` a finite projective bicommutative
Hopf algebra over `R`, and `K` such an algebra over `S`. If `g : S ⊗[R] H → K` represents a
group map into the pullback of the realization of `H`, its composite with the first projection
is represented by `h ↦ g (1 ⊗ h)` under the Hopf-spectrum identifications.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]

private theorem cancelChange {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {I J : C} {A B K L : D} (j : I ≅ J) (k : K ≅ L) (b : A ⟶ B) (a : A ⟶ K) (c : L ⟶ P.obj J)
    (r : B ⟶ L) (u : A ⟶ P.obj I) (hn : a ≫ k.hom = b ≫ r)
    (hw : a ≫ (k.hom ≫ c ≫ P.map j.inv) = u) : b ≫ r ≫ c = u ≫ P.map j.hom := by
  rw [← hw, ← Category.assoc b, ← hn]
  simp only [Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.comp_id]

private theorem diag {C : Type*} [Category C] {A B K L M X Y : C}
    (b : A ⟶ B) (r : B ⟶ K) (c : K ⟶ L) (u : A ⟶ M) (k : M ⟶ L) (p : L ⟶ Y)
    (q : M ⟶ X) (g : X ⟶ Y) (w : K ⟶ Y) (h : b ≫ r ≫ c = u ≫ k)
    (h₁ : c ≫ p = w) (h₂ : k ≫ p = q ≫ g) : b ≫ r ≫ w = u ≫ q ≫ g := by
  simpa only [Category.assoc, h₁, h₂] using congrArg (· ≫ p) h

private theorem projNat {R S : Scheme} (f : S ⟶ R) {A B K : Grp (Over S)} {X Y : Grp (Over R)}
    (j : X ⟶ Y) (b : A ⟶ B) (r : B ⟶ K) (c : K ⟶ (Over.pullback f).mapGrp.obj Y)
    (u : A ⟶ (Over.pullback f).mapGrp.obj X) (w : K.X.left ⟶ Y.X.left)
    (h : b ≫ r ≫ c = u ≫ (Over.pullback f).mapGrp.map j)
    (hw : c.hom.hom.left ≫ pullback.fst Y.X.hom f = w) :
    b.hom.hom.left ≫ r.hom.hom.left ≫ w = u.hom.hom.left ≫ pullback.fst X.X.hom f ≫
      j.hom.hom.left := by
  exact diag b.hom.hom.left r.hom.hom.left c.hom.hom.left u.hom.hom.left
    ((Over.pullback f).map j.hom.hom).left (pullback.fst Y.X.hom f) (pullback.fst X.X.hom f)
    j.hom.hom.left w
    (congrArg (fun q : A ⟶ (Over.pullback f).mapGrp.obj Y => q.hom.hom.left) h) hw
    (pullback.lift_fst _ _ _)

/-- On a scalar-extended Hopf spectrum the projection to the original group evaluates the
coordinate map on the right tensor factor. -/
theorem realized_fst [Algebra R S] (H : Hopf R) (K : Hopf S) (g : (extendHopf R S).obj H ⟶ K)
    (u : (geom S).functor.obj (op K) ⟶
      (pullGroups R S (baseSpecMap R S)).obj ((geom R).functor.obj (op H)))
    (w : (geom S).functor.map g.op ≫ (realizedChange R S).hom.app (op H) = u) :
    ((functorCompιIso S).hom.app (op K)).hom.hom.left ≫
        (groupSpecMap S g).hom.hom.left ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).toRingHom) =
      u.hom.hom.hom.hom.left ≫ pullback.fst ((geom R).functor.obj (op H)).obj.obj.X.hom
        (baseSpecMap R S) ≫ ((functorCompιIso R).hom.app (op H)).hom.hom.left := by
  let P := (Over.pullback (baseSpecMap R S)).mapGrp
  let j := (functorCompιIso R).app (op H)
  let k := (functorCompιIso S).app (op ((extendHopf R S).obj H))
  let l := (functorCompιIso S).app (op K)
  have hw := congrArg (rawGrp S).map w
  rw [Functor.map_comp, realizedChange_underlying] at hw
  have hn := (functorCompιIso S).hom.naturality g.op
  have hc := cancelChange P j k l.hom ((rawGrp S).map ((geom S).functor.map g.op))
    (pullSpecIso R S H).inv (groupSpecMap S g) ((rawGrp S).map u) hn hw
  exact projNat (baseSpecMap R S) j.hom l.hom (groupSpecMap S g) (pullSpecIso R S H).inv
    ((rawGrp S).map u) _ hc (pullSpecIso_inv_fst R S H)

end MathlibExt.CartierFV
