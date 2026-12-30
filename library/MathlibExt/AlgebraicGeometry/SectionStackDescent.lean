/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SectionStack
public import MathlibExt.AlgebraicGeometry.CartesianLineSpace
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Descent for the stack of sections

First descend in the base stack. For a fixed object there, descend the extra coordinate
as a map into its representing scheme, using subcanonicity of the fppf topology.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections
open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {M : FPModule X} {T U V : Over S} {I : Type 1} {Y : I → Over S}
  {f : ∀ i, Y i ⟶ T}

private theorem proj_hom (x : Pair M T) (a : U ⟶ T) (b : V ⟶ U) (c : V ⟶ T)
    (h : a.op.toLoc ≫ b.op.toLoc = c.op.toLoc) :
    (Pair.forget M V).map
      (((pairs M).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h).hom.toNatTrans.app x) =
    (X.toPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h).hom.toNatTrans.app x.obj := by
  have e : b ≫ a = c := Quiver.Hom.op_inj (Discrete.eq_of_hom (eqToHom h))
  subst c
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  rfl

private theorem proj_inv (x : Pair M T) (a : U ⟶ T) (b : V ⟶ U) (c : V ⟶ T)
    (h : a.op.toLoc ≫ b.op.toLoc = c.op.toLoc) :
    (Pair.forget M V).map
      (((pairs M).mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h).inv.toNatTrans.app x) =
    (X.toPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc h).inv.toNatTrans.app x.obj := by
  have e : b ≫ a = c := Quiver.Hom.op_inj (Discrete.eq_of_hom (eqToHom h))
  subst c
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  rfl

private def underlying (D : (pairs M).DescentData f) : X.toPseudofunctor.DescentData f where
  obj i := (D.obj i).obj
  hom V q i j a b ha hb := (Pair.forget M V).map (D.hom q a b ha hb)
  hom_self V q i a ha := congrArg (Pair.forget M V).map (D.hom_self q a ha)
  hom_comp V q i j k a b c ha hb hc :=
    congrArg (Pair.forget M V).map (D.hom_comp q a b c ha hb hc)
  pullHom_hom V' V g q q' hq i j a b ha hb ga gb hga hgb := by
    subst ga gb
    have e := congrArg (Pair.forget M V').map
      (D.pullHom_hom g q q' hq a b ha hb _ _ rfl rfl)
    simp only [pullHom, op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp] at e ⊢
    exact e

private theorem proj_data (x : Pair M T) (q : V ⟶ T) {i j : I} (a : V ⟶ Y i) (b : V ⟶ Y j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (Pair.forget M V).map (((pairs M).toDescentData f |>.obj x).hom q a b ha hb) =
      ((X.toPseudofunctor.toDescentData f).obj x.obj).hom q a b ha hb := by
  simp only [toDescentData, DescentData.ofObj, Functor.map_comp, proj_inv, proj_hom]

private def underlyingHom {x y : Pair M T}
    (k : ((pairs M).toDescentData f).obj x ⟶ ((pairs M).toDescentData f).obj y) :
    (X.toPseudofunctor.toDescentData f).obj x.obj ⟶
      (X.toPseudofunctor.toDescentData f).obj y.obj where
  hom i := (Pair.forget M (Y i)).map (k.hom i)
  comm V q i j a b ha hb := by
    have h := congrArg (Pair.forget M V).map (k.comm q a b ha hb)
    rw [Functor.map_comp, Functor.map_comp, proj_data, proj_data] at h
    exact h

/-- For a cover on the slice fppf site, glue compatible maps into a small scheme by
`GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable` and
`Presieve.isSheafFor_arrows_iff` after applying `Sieve.overEquiv_ofArrows`. -/
private theorem glue_maps (hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology.over S T)
    {Z : Scheme.{0}} (m : ∀ i, (Y i).left ⟶ Z)
    (h : ∀ ⦃V : Over S⦄ ⦃i j : I⦄ (a : V ⟶ Y i) (b : V ⟶ Y j),
      a ≫ f i = b ≫ f j → a.left ≫ m i = b.left ≫ m j) :
    ∃! g : T.left ⟶ Z, ∀ i, (f i).left ≫ g = m i := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at hf
  have hs : Presieve.IsSheafFor (yoneda.obj Z) (Presieve.ofArrows
      (fun i => (Y i).left) (fun i => (f i).left)) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fppfTopology) _).isSheafFor _ hf
  apply (Presieve.isSheafFor_arrows_iff _ _).mp hs m
  intro i j W a b e
  let V : Over S := Over.mk (a ≫ (Y i).hom)
  let l : V ⟶ Y i := Over.homMk a rfl
  let r : V ⟶ Y j := Over.homMk b (by
    change b ≫ (Y j).hom = a ≫ (Y i).hom
    rw [← Over.w (f i), ← Over.w (f j), ← Category.assoc, ← Category.assoc, e])
  exact h l r (Over.OverMorphism.ext e)

private theorem scheme_ext (hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology.over S T)
    {Z : Scheme.{0}} {g g' : T.left ⟶ Z} (e : ∀ i, (f i).left ≫ g = (f i).left ≫ g') :
    g = g' := by
  apply (glue_maps hf (fun i => (f i).left ≫ g') ?_).unique e (fun _ => rfl)
  intro V i j a b h
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun k => k.left ≫ g') h

variable (hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology.over S T)

include hf in
private theorem separated {x : X.Fibre T} (A : Representation M (point T x))
    (s r : Sections M (point T x))
    (e : ∀ i, res (cart (f i) x) s = res (cart (f i) x) r) : s = r := by
  apply A.inj (𝟙 _)
  apply scheme_ext hf
  intro i
  change (cart (f i) x).base.left ≫ _ = (cart (f i) x).base.left ≫ _
  rw [A.natural, A.natural, e]

include hf in
private theorem fully (A : ∀ t, Representation M t) {x y : Pair M T}
    (k : ((pairs M).toDescentData f).obj x ⟶ ((pairs M).toDescentData f).obj y) :
    ∃ l : x ⟶ y, ((pairs M).toDescentData f).map l = k := by
  have := X.toPseudofunctor.isEquivalence_toDescentData f hf
  obtain ⟨l, hl⟩ := (X.toPseudofunctor.toDescentData f).map_surjective (underlyingHom k)
  have he (i : I) : (pull X (f i)).map l = (Pair.forget M _).map (k.hom i) :=
    congrArg (fun m => m.hom i) hl
  have h : res (vert (X := X) l) y.val = x.val := by
    apply separated hf (A _)
    intro i
    rw [← res_comp, ← cart_natural, res_comp, he]
    exact (k.hom i).property
  refine ⟨⟨l,h⟩, DescentData.hom_ext fun i => ?_⟩
  exact eq_of_map (he i)

include hf in
private theorem faithful {x y : Pair M T} {k l : x ⟶ y}
    (h : ((pairs M).toDescentData f).map k = ((pairs M).toDescentData f).map l) : k = l := by
  have := X.toPseudofunctor.isEquivalence_toDescentData f hf
  apply eq_of_map
  apply (X.toPseudofunctor.toDescentData f).map_injective
  apply DescentData.hom_ext
  intro i
  exact congrArg (fun m => (Pair.forget M _).map (m.hom i)) h

private theorem cart_comp (x : X.Fibre T) (a : U ⟶ T) (b : V ⟶ U) (c : V ⟶ T)
    (h : a.op.toLoc ≫ b.op.toLoc = c.op.toLoc) :
    cart b ((pull X a).obj x) ≫ cart a x =
      vert (X := X) ((X.toPseudofunctor.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
        h).inv.toNatTrans.app x) ≫ cart c x := by
  have e : b ≫ a = c := Quiver.Hom.op_inj (Discrete.eq_of_hom (eqToHom h))
  subst c
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  erw [vert_cart]
  refine CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  simp [cart, point]

private theorem cart_data (x : X.Fibre T) (q : V ⟶ T) {i j : I}
    (a : V ⟶ Y i) (b : V ⟶ Y j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    vert (X := X) (((X.toPseudofunctor.toDescentData f).obj x).hom q a b ha hb) ≫
      cart b ((pull X (f j)).obj x) ≫ cart (f j) x =
      cart a ((pull X (f i)).obj x) ≫ cart (f i) x := by
  rw [cart_comp x (f j) b q (by rw [← hb, op_comp, Quiver.Hom.comp_toLoc]),
    cart_comp x (f i) a q (by rw [← ha, op_comp, Quiver.Hom.comp_toLoc]), ← Category.assoc]
  congr 1
  unfold vert
  erw [← (CoGrothendieck.ι X.toPseudofunctor V).map_comp]
  simp only [toDescentData, DescentData.ofObj, Category.assoc, ← Cat.Hom₂.comp_app,
    Iso.hom_inv_id, Category.comp_id]

section
variable (D : (pairs M).DescentData f) {x : X.Fibre T}
  (e : (X.toPseudofunctor.toDescentData f).obj x ≅ underlying D)

private def localSection (i : I) : Sections M (point (Y i) ((pull X (f i)).obj x)) :=
  res (vert (X := X) (e.hom.hom i)) (D.obj i).val

private theorem overlap (q : V ⟶ T) {i j : I} (a : V ⟶ Y i) (b : V ⟶ Y j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    res (vert (X := X) (((X.toPseudofunctor.toDescentData f).obj x).hom q a b ha hb))
      (res (cart b ((pull X (f j)).obj x)) (localSection D e j)) =
      res (cart a ((pull X (f i)).obj x)) (localSection D e i) := by
  have hw : res (vert (X := X) ((underlying D).hom q a b ha hb))
      (res (cart b (D.obj j).obj) (D.obj j).val) =
      res (cart a (D.obj i).obj) (D.obj i).val := (D.hom q a b ha hb).property
  have h := e.hom.comm q a b ha hb
  have mv (i : I) (a : V ⟶ Y i) :
      res (cart a ((pull X (f i)).obj x)) (localSection D e i) =
      res (vert (X := X) ((pull X a).map (e.hom.hom i)))
        (res (cart a (D.obj i).obj) (D.obj i).val) := by
    unfold localSection
    rw [← res_comp, ← cart_natural, res_comp]
    rfl
  rw [mv j, mv i, ← res_comp, ← hw]
  conv_rhs => rw [← res_comp]
  congr 1
  unfold vert
  erw [← (CoGrothendieck.ι X.toPseudofunctor V).map_comp,
    ← (CoGrothendieck.ι X.toPseudofunctor V).map_comp]
  exact congrArg (CoGrothendieck.ι X.toPseudofunctor V).map h.symm

private lemma compatible (A : Representation M (point T x)) {i j : I}
    (a : V ⟶ Y i) (b : V ⟶ Y j) (h : a ≫ f i = b ≫ f j) :
    a.left ≫ A.coord (cart (f i) x) (localSection D e i) =
    b.left ≫ A.coord (cart (f j) x) (localSection D e j) := by
  let k := ((X.toPseudofunctor.toDescentData f).obj x).hom (b ≫ f j) a b h rfl
  let p := cart a ((pull X (f i)).obj x)
  let r := cart b ((pull X (f j)).obj x)
  have he := A.natural (vert (X := X) k) (r ≫ cart (f j) x) (res r (localSection D e j))
  have id : (vert (X := X) k).base.left = 𝟙 V.left := rfl
  erw [id, Category.id_comp, cart_data x (b ≫ f j) a b h rfl,
    overlap D e (b ≫ f j) a b h rfl] at he
  exact (A.natural p _ _).trans (he.symm.trans (A.natural r _ _).symm)

include hf in
private theorem descend (A : Representation M (point T x)) :
    ∃ s : Sections M (point T x), ∀ i, res (cart (f i) x) s = localSection D e i := by
  obtain ⟨g, hg, _⟩ := glue_maps hf (fun i => A.coord (cart (f i) x) (localSection D e i))
    (fun _ _ _ => compatible D e A)
  have hw : g ≫ A.proj = 𝟙 T.left := by
    apply scheme_ext hf
    intro i
    rw [← Category.assoc, hg, A.over, Category.comp_id]
  obtain ⟨s, hs⟩ := A.surj (𝟙 _) g hw
  refine ⟨s, fun i => A.inj (cart (f i) x) ?_⟩
  have hi := A.natural (cart (f i) x) (𝟙 _) s
  rw [hs, Category.comp_id] at hi
  exact hi.symm.trans (hg i)

include hf in
private theorem effective (A : ∀ t, Representation M t) :
    ∃ z : Pair M T, Nonempty (((pairs M).toDescentData f).obj z ≅ D) := by
  have := X.toPseudofunctor.isEquivalence_toDescentData f hf
  let x := (X.toPseudofunctor.toDescentData f).objPreimage (underlying D)
  let e := (X.toPseudofunctor.toDescentData f).objObjPreimageIso (underlying D)
  obtain ⟨s, hs⟩ := descend hf D e (A _)
  let z : Pair M T := ⟨x,s⟩
  let r (i : I) : ((pairs M).toDescentData f |>.obj z).obj i ≅ D.obj i :=
    Pair.iso (x := (reindex M (f i)).obj z) (y := D.obj i)
      ⟨e.hom.hom i, e.inv.hom i, congrArg (fun m => m.hom i) e.hom_inv_id,
        congrArg (fun m => m.hom i) e.inv_hom_id⟩ (hs i).symm
  refine ⟨z, ⟨DescentData.isoMk r ?_⟩⟩
  intro V q i j a b ha hb
  apply eq_of_map
  rw [Functor.map_comp, Functor.map_comp, proj_data]
  exact e.hom.comm q a b ha hb

end

include hf in
private theorem equivalence (A : ∀ t, Representation M t) :
    ((pairs M).toDescentData f).IsEquivalence := by
  constructor
  · exact ⟨fun {_ _ _ _} e => faithful hf e⟩
  · exact ⟨fun {_ _} k => fully hf A k⟩
  · exact ⟨fun D => effective hf D A⟩

/-- When sections of an `FPModule` on a stack over a small scheme are
represented over each point, the groupoids of pairs satisfy fppf descent. -/
public theorem isStack (A : ∀ t, Representation M t) :
    (pairs M).IsStack (Scheme.fppfTopology.over S) := by
  apply IsStack.of_isStackFor
  intro T R hR
  rw [isStackFor_iff]
  exact equivalence (by rwa [Sieve.ofArrows_category]) A

/-- The fppf stack of sections of a finitely presented cartesian affine module
of constant finite rank on a stack over a small scheme. -/
@[expose] public def sectionStack {r : ℕ} (h : HasConstantRank M r) : Stack S where
  toPseudofunctor := pairs M
  isGroupoid T := inferInstanceAs (IsGroupoid (Pair M T))
  isStack := isStack (sectionSpace h)

/-- For an `FPModule` of constant finite rank on a stack over a small scheme, the map
from its stack of sections to the original stack. -/
public abbrev bundleProjection {r : ℕ} (h : HasConstantRank M r) :
    StackHom (sectionStack h) X := projection M

end Sections
end AlgebraicGeometry.StackVectorBundles
