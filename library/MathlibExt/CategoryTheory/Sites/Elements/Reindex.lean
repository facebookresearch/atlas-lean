/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.Elements.SliceEquivalence
public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Reindexing sheaves on sites of elements

For a Grothendieck topology `J` on a category `C` and a morphism `a : D ⟶ A` of sheaves of types,
the functor `(NatTrans.mapElements a.hom).op : D.obj.Elementsᵒᵖ ⥤ A.obj.Elementsᵒᵖ` is continuous,
so precomposition along it is Mathlib's
`(NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) _ _`. Under the equivalences
`Sheaf.overEquivElements`, this reindexing is the pullback `Over.pullback a : Over A ⥤ Over D`:

* `Sheaf.pullbackFiberEquiv` identifies the fiber of `pullback.snd M.hom a` over `(X, d)` with
  the fiber of `M.hom` over `(X, a.hom.app X d)` by the first projection;
* `Sheaf.overPullbackElementsIso a` is the resulting natural isomorphism, and it is coherent with
  Mathlib's `Over.pullbackId` and `Over.pullbackComp` (`Sheaf.overPullbackElementsIso_id` and
  `Sheaf.overPullbackElementsIso_comp`);
* `Sheaf.elementsReindexAdjunction a` exhibits the reindexing as a right adjoint, with left
  adjoint transported from `Over.map a`, so it preserves all limits.

Similarly, `Sheaf.elementsRestrictionAdjunction A` exhibits the restriction of sheaves on `C` along
the projection `(Functor.Elements.π A.obj).leftOp` as a right adjoint, whose left adjoint sends a
sheaf on the site of elements to its total sheaf.

The universes of `C` and the value universe `w` are independent, and no sheafification or size
condition is assumed.

## References

* [Stacks Project, Lemma 7.30.6 (Tag 04IR)](https://stacks.math.columbia.edu/tag/04IR): for a
  morphism of sheaves `s : G → F`, the localization of `Sh(C)/F` at `G → F` sends `H → F` to
  `H ×_F G → G`, and its left adjoint sends `E → G` to its composite with `s`.
-/

@[expose] public section

namespace CategoryTheory

open Opposite Limits Functor.Elements

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

variable {A D : Sheaf J (Type w)}

section PullbackObj

variable {B : Sheaf J (Type w)} (f : B ⟶ A) (g : D ⟶ A) (Y : Cᵒᵖ)

/-- For morphisms `f : B ⟶ A` and `g : D ⟶ A` in `Sheaf J (Type w)` and `Y : Cᵒᵖ`, the bijection
between `(pullback f g).obj.obj Y` and the pairs `(b, d)` with `f.hom.app Y b = g.hom.app Y d`,
sending a point to its two projections `(pullback.fst f g).hom.app Y` and
`(pullback.snd f g).hom.app Y`. -/
noncomputable def pullbackObjEquiv :
    (pullback f g).obj.obj Y ≃ Types.PullbackObj (f.hom.app Y) (g.hom.app Y) :=
  PullbackCone.IsLimit.equivPullbackObj
    (isLimitOfHasPullbackOfPreservesLimit
      (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj Y) f g)

/-- The first coordinate of `pullbackObjEquiv f g Y z` is `(pullback.fst f g).hom.app Y z`. -/
@[simp]
lemma pullbackObjEquiv_apply_fst (z : (pullback f g).obj.obj Y) :
    (pullbackObjEquiv f g Y z).1.1 = (pullback.fst f g).hom.app Y z :=
  PullbackCone.IsLimit.equivPullbackObj_apply_fst _ _

/-- The second coordinate of `pullbackObjEquiv f g Y z` is `(pullback.snd f g).hom.app Y z`. -/
@[simp]
lemma pullbackObjEquiv_apply_snd (z : (pullback f g).obj.obj Y) :
    (pullbackObjEquiv f g Y z).1.2 = (pullback.snd f g).hom.app Y z :=
  PullbackCone.IsLimit.equivPullbackObj_apply_snd _ _

/-- The point `(pullbackObjEquiv f g Y).symm x` has first projection `x.1.1`. -/
@[simp]
lemma fst_pullbackObjEquiv_symm_apply (x : Types.PullbackObj (f.hom.app Y) (g.hom.app Y)) :
    (pullback.fst f g).hom.app Y ((pullbackObjEquiv f g Y).symm x) = x.1.1 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst (isLimitOfHasPullbackOfPreservesLimit
    (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj Y) f g) x

/-- The point `(pullbackObjEquiv f g Y).symm x` has second projection `x.1.2`. -/
@[simp]
lemma snd_pullbackObjEquiv_symm_apply (x : Types.PullbackObj (f.hom.app Y) (g.hom.app Y)) :
    (pullback.snd f g).hom.app Y ((pullbackObjEquiv f g Y).symm x) = x.1.2 :=
  PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd (isLimitOfHasPullbackOfPreservesLimit
    (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj Y) f g) x

/-- Two points of `(pullback f g).obj.obj Y` with the same two projections are equal. -/
lemma pullbackObj_ext {z z' : (pullback f g).obj.obj Y}
    (h₁ : (pullback.fst f g).hom.app Y z = (pullback.fst f g).hom.app Y z')
    (h₂ : (pullback.snd f g).hom.app Y z = (pullback.snd f g).hom.app Y z') : z = z' :=
  (pullbackObjEquiv f g Y).injective
    (Subtype.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)))

end PullbackObj

section Pullback

variable (a : D ⟶ A)

/-- For `a : D ⟶ A` in `Sheaf J (Type w)`, `M : Over A` and an element `U = (X, d)` of `D.obj`,
the bijection between the fiber of `pullback.snd M.hom a` over `(X, d)` and the fiber of `M.hom`
over `(X, a.hom.app X d)`. It sends `z` to `(pullback.fst M.hom a).hom.app X z`; its inverse sends
`m` to the point `(pullbackObjEquiv M.hom a X).symm ⟨(m, d), _⟩` of the pullback, whose first and
second projections are `m` and `d`. -/
noncomputable def pullbackFiberEquiv (M : Over A) (U : D.obj.Elementsᵒᵖ) :
    {z : (pullback M.hom a).obj.obj U.unop.obj //
        (pullback.snd M.hom a).hom.app U.unop.obj z = U.unop.val} ≃
      {m : M.left.obj.obj U.unop.obj //
        M.hom.hom.app U.unop.obj m = a.hom.app U.unop.obj U.unop.val} where
  toFun z := ⟨(pullback.fst M.hom a).hom.app _ z.1,
    (congrArg (fun q ↦ q.hom.app U.unop.obj z.1) (pullback.condition (f := M.hom) (g := a))).trans
      (congrArg (a.hom.app U.unop.obj) z.2)⟩
  invFun m := ⟨(pullbackObjEquiv M.hom a U.unop.obj).symm ⟨(m.1, U.unop.val), m.2⟩,
    snd_pullbackObjEquiv_symm_apply _ _ _ _⟩
  left_inv z := Subtype.ext (pullbackObj_ext _ _ _ (fst_pullbackObjEquiv_symm_apply _ _ _ _)
    ((snd_pullbackObjEquiv_symm_apply _ _ _ _).trans z.2.symm))
  right_inv _ := Subtype.ext (fst_pullbackObjEquiv_symm_apply _ _ _ _)

/-- The bijection `pullbackFiberEquiv a M U` sends `z` to `(pullback.fst M.hom a).hom.app X z`. -/
@[simp]
lemma pullbackFiberEquiv_apply_coe (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (z : {z : (pullback M.hom a).obj.obj U.unop.obj //
      (pullback.snd M.hom a).hom.app U.unop.obj z = U.unop.val}) :
    (pullbackFiberEquiv a M U z).1 = (pullback.fst M.hom a).hom.app U.unop.obj z.1 :=
  rfl

/-- The inverse of `pullbackFiberEquiv a M U` sends `m` to a point of the pullback whose first
projection is `m`. -/
@[simp]
lemma fst_pullbackFiberEquiv_symm_apply_coe (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (m : {m : M.left.obj.obj U.unop.obj //
      M.hom.hom.app U.unop.obj m = a.hom.app U.unop.obj U.unop.val}) :
    (pullback.fst M.hom a).hom.app U.unop.obj ((pullbackFiberEquiv a M U).symm m).1 = m.1 :=
  fst_pullbackObjEquiv_symm_apply _ _ _ _

/-- The inverse of `pullbackFiberEquiv a M U` sends `m` to a point of the pullback whose second
projection is the element `U.unop.val` of `D`. -/
@[simp]
lemma snd_pullbackFiberEquiv_symm_apply_coe (M : Over A) (U : D.obj.Elementsᵒᵖ)
    (m : {m : M.left.obj.obj U.unop.obj //
      M.hom.hom.app U.unop.obj m = a.hom.app U.unop.obj U.unop.val}) :
    (pullback.snd M.hom a).hom.app U.unop.obj ((pullbackFiberEquiv a M U).symm m).1 =
      U.unop.val :=
  snd_pullbackObjEquiv_symm_apply _ _ _ _

/-- For `a : D ⟶ A` in `Sheaf J (Type w)`, the natural isomorphism
`Over.pullback a ⋙ (overEquivElements D).functor ≅ (overEquivElements A).functor ⋙ R`, where
`R = (NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) _ _` precomposes with
`(X, d) ↦ (X, a.hom.app X d)`. Its component at `M` and `(X, d)` is `pullbackFiberEquiv a M`:
the first projection of the pullback, with inverse given by the pullback point with projections
`m` and `d`. -/
noncomputable def overPullbackElementsIso :
    Over.pullback a ⋙ (overEquivElements D).functor ≅
      (overEquivElements A).functor ⋙ (NatTrans.mapElements a.hom).op.sheafPushforwardContinuous
        (Type w) (J.elements D.obj) (J.elements A.obj) :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun U ↦ (pullbackFiberEquiv a M U.unop).toIso)
      (fun {U V} g ↦ by
        apply ConcreteCategory.hom_ext
        intro z
        apply Subtype.ext
        exact NatTrans.naturality_apply (pullback.fst M.hom a).hom g.unop.unop.hom z.1)))
    (fun {M N} f ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      have h : ((Over.pullback a).map f).left ≫ pullback.fst N.hom a =
          pullback.fst M.hom a ≫ f.left := by
        simp only [Over.pullback_map_left, pullback.lift_fst]
      exact congrArg (fun q ↦ q.hom.app U.unop.unop.obj z.1) h)

/-- The component of `overPullbackElementsIso a` at `M` and `(X, d)` is
`pullbackFiberEquiv a M (X, d)`. -/
lemma overPullbackElementsIso_hom_app_hom_app (M : Over A) (U : D.obj.Elementsᵒᵖ) :
    ((overPullbackElementsIso a).hom.app M).hom.app (op U) = (pullbackFiberEquiv a M U).toIso.hom :=
  rfl

/-- The inverse of `overPullbackElementsIso a` at `M` and `(X, d)` is the inverse of
`pullbackFiberEquiv a M (X, d)`. -/
lemma overPullbackElementsIso_inv_app_hom_app (M : Over A) (U : D.obj.Elementsᵒᵖ) :
    ((overPullbackElementsIso a).inv.app M).hom.app (op U) = (pullbackFiberEquiv a M U).toIso.inv :=
  rfl

/-- Identity law: the component of `overPullbackElementsIso (𝟙 A)` at `M`, followed by Mathlib's
identification `Functor.sheafPushforwardContinuousId` of reindexing along the identity functor
of `A.obj.Elementsᵒᵖ` with the identity, is the image of `Over.pullbackId.hom.app M` under
`(overEquivElements A).functor`. -/
theorem overPullbackElementsIso_id (M : Over A) :
    (overPullbackElementsIso (𝟙 A)).hom.app M ≫
        (Functor.sheafPushforwardContinuousId (Type w) (J.elements A.obj)).hom.app
          ((overEquivElements A).functor.obj M) =
      (overEquivElements A).functor.map (Over.pullbackId.hom.app M) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  exact (congrArg (fun q ↦ q.hom.app U.unop.unop.obj z.1) (Over.pullbackId_hom_app_left M)).symm

/-- For `a : D ⟶ A` in `Sheaf J (Type w)`, the adjunction whose right adjoint is the reindexing
`(NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) _ _` and whose left adjoint is
`(overEquivElements D).inverse ⋙ Over.map a ⋙ (overEquivElements A).functor`: a sheaf `F` on the
site of elements of `D` goes to the fibers over the elements of `A` of the total sheaf of `F` mapped
to `A` by `a`. It is obtained from `Over.mapPullbackAdj a` through the two equivalences and
`overPullbackElementsIso a`. -/
noncomputable def elementsReindexAdjunction :
    (overEquivElements D).inverse ⋙ Over.map a ⋙ (overEquivElements A).functor ⊣
      (NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) (J.elements D.obj)
        (J.elements A.obj) :=
  (((overEquivElements D).symm.toAdjunction.comp (Over.mapPullbackAdj a)).comp
    (overEquivElements A).toAdjunction).ofNatIsoRight
    (Iso.inverseCompIso (overPullbackElementsIso a))

instance : ((NatTrans.mapElements a.hom).op.sheafPushforwardContinuous (Type w) (J.elements D.obj)
    (J.elements A.obj)).IsRightAdjoint :=
  (elementsReindexAdjunction a).isRightAdjoint

end Pullback

section Composition

variable {E : Sheaf J (Type w)} (b : E ⟶ D) (a : D ⟶ A)

/-- Composition law: for `b : E ⟶ D` and `a : D ⟶ A`, the image of
`(Over.pullbackComp b a).hom.app M` followed by the component of `overPullbackElementsIso b` at
`(Over.pullback a).obj M`, by the reindexing along `(NatTrans.mapElements b.hom).op` of the
component of `overPullbackElementsIso a` at `M` and by Mathlib's composition isomorphism
`Functor.sheafPushforwardContinuousComp`, is the component of `overPullbackElementsIso (b ≫ a)`
at `M`. -/
theorem overPullbackElementsIso_comp (M : Over A) :
    (overEquivElements E).functor.map ((Over.pullbackComp b a).hom.app M) ≫
        (overPullbackElementsIso b).hom.app ((Over.pullback a).obj M) ≫
        ((NatTrans.mapElements b.hom).op.sheafPushforwardContinuous (Type w) (J.elements E.obj)
          (J.elements D.obj)).map ((overPullbackElementsIso a).hom.app M) ≫
        (Functor.sheafPushforwardContinuousComp (NatTrans.mapElements b.hom).op
          (NatTrans.mapElements a.hom).op (Type w) (J.elements E.obj) (J.elements D.obj)
          (J.elements A.obj)).hom.app ((overEquivElements A).functor.obj M) =
      (overPullbackElementsIso (b ≫ a)).hom.app M := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  exact congrArg (fun q ↦ q.hom.app U.unop.unop.obj z.1) (Over.pullbackComp_hom_app_fst_fst b a M)

end Composition

section Restriction

variable (A)

/-- For a sheaf `A : Sheaf J (Type w)`, the adjunction whose right adjoint is the restriction
`(Functor.Elements.π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J`,
`S ↦ ((X, a) ↦ S.obj.obj X)`, and whose left adjoint
`(overEquivElements A).inverse ⋙ Over.forget A` sends a sheaf `F` on the site of elements to its
total sheaf `X ↦ Σ a : A.obj.obj X, F.obj.obj (op (op (X, a)))`. A morphism `φ` from the total
sheaf of `F` to `S` corresponds to the morphism of sheaves on the site of elements whose
component at `(X, a)` is `s ↦ φ.hom.app X ⟨a, s⟩`; conversely `ψ` corresponds to
`⟨a, s⟩ ↦ ψ.hom.app (X, a) s`. -/
def elementsRestrictionAdjunction :
    (overEquivElements A).inverse ⋙ Over.forget A ⊣
      (π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J :=
  Adjunction.mkOfHomEquiv
    { homEquiv F S :=
        { toFun φ := ObjectProperty.homMk
            { app U := ↾fun s ↦ φ.hom.app U.unop.unop.obj ⟨U.unop.unop.val, s⟩
              naturality U V g := by
                apply ConcreteCategory.hom_ext
                intro s
                change φ.hom.app V.unop.unop.obj ⟨V.unop.unop.val, F.obj.map g s⟩ =
                  S.obj.map g.unop.unop.hom (φ.hom.app U.unop.unop.obj ⟨U.unop.unop.val, s⟩)
                rw [← NatTrans.naturality_apply φ.hom]
                exact congrArg (φ.hom.app V.unop.unop.obj)
                  (sigma_map_eq (opOp A.obj.Elements ⋙ F.obj) g.unop.unop
                    (homMk (x := U.unop.unop) (y := A.obj.elementsMk V.unop.unop.obj
                      (A.obj.map g.unop.unop.hom U.unop.unop.val)) g.unop.unop.hom rfl) rfl s) }
          invFun ψ := ObjectProperty.homMk
            { app X := ↾fun z ↦ ψ.hom.app (op (op (A.obj.elementsMk X z.1))) z.2
              naturality X Y f := by
                apply ConcreteCategory.hom_ext
                rintro ⟨a, s⟩
                exact NatTrans.naturality_apply ψ.hom (homMk (x := A.obj.elementsMk X a)
                  (y := A.obj.elementsMk Y (A.obj.map f a)) f rfl).op.op s }
          left_inv φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦
            ConcreteCategory.hom_ext _ _ fun z ↦ rfl))
          right_inv ψ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦
            ConcreteCategory.hom_ext _ _ fun s ↦ rfl)) }
      homEquiv_naturality_left_symm f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦
        ConcreteCategory.hom_ext _ _ fun z ↦ rfl))
      homEquiv_naturality_right f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦
        ConcreteCategory.hom_ext _ _ fun s ↦ rfl)) }

/-- The bijection of `elementsRestrictionAdjunction A` sends `φ` to the morphism with component
`s ↦ φ.hom.app X ⟨a, s⟩` at `(X, a)`. -/
lemma elementsRestrictionAdjunction_homEquiv_apply_hom_app
    (F : Sheaf (J.elements A.obj) (Type w)) (S : Sheaf J (Type w))
    (φ : ((overEquivElements A).inverse ⋙ Over.forget A).obj F ⟶ S) (U : A.obj.Elementsᵒᵖ)
    (s : F.obj.obj (op U)) :
    ((elementsRestrictionAdjunction A).homEquiv F S φ).hom.app (op U) s =
      φ.hom.app U.unop.obj ⟨U.unop.val, s⟩ :=
  rfl

/-- The inverse bijection of `elementsRestrictionAdjunction A` sends `ψ` to the morphism with
component `⟨a, s⟩ ↦ ψ.hom.app (X, a) s` at `X`. -/
lemma elementsRestrictionAdjunction_homEquiv_symm_apply_hom_app
    (F : Sheaf (J.elements A.obj) (Type w)) (S : Sheaf J (Type w))
    (ψ : F ⟶ ((π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J).obj S)
    (X : Cᵒᵖ) (a : A.obj.obj X) (s : F.obj.obj (op (op (A.obj.elementsMk X a)))) :
    (((elementsRestrictionAdjunction A).homEquiv F S).symm ψ).hom.app X ⟨a, s⟩ =
      ψ.hom.app (op (op (A.obj.elementsMk X a))) s :=
  rfl

instance : ((π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj)
    J).IsRightAdjoint :=
  (elementsRestrictionAdjunction A).isRightAdjoint

end Restriction

end Sheaf

end CategoryTheory
