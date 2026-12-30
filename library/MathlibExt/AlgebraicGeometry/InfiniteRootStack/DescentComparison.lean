/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Pullback

/-!
# Transition functors on canonical descent data

On an overlap the two routes to the base agree. Applying pseudonaturality along either route
therefore compares the canonical descent arrows of an object and of its image.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite GeneralStackGeometry

universe u v
variable {X : Scheme.{u}} {S S' : RelativeStack X} (t : Hom S S')
  {a b c : LocallyDiscrete (Over X)ᵒᵖ}

/-- The base-change comparison around the two sides of a composable pair. -/
def iterSquare (f : a ⟶ b) (g : b ⟶ c) (x : S.Fibre a.as.unop) :=
  (baseMap S' g).mapIso ((baseSquare t f).app x) ≪≫ (baseSquare t g).app ((baseMap S f).obj x)

private lemma iterSquare_comp (f : a ⟶ b) (g : b ⟶ c) (q : a ⟶ c) (h : f ≫ g = q)
    (x : S.Fibre a.as.unop) :
    (baseSquare t q).hom.app x ≫ (t.app c).toFunctor.map
        ((S.toPseudofunctor.mapComp' f g q h).hom.toNatTrans.app x) =
      (S'.toPseudofunctor.mapComp' f g q h).hom.toNatTrans.app ((t.app a).toFunctor.obj x) ≫
        (iterSquare t f g x).hom := by
  subst q
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  let e := (t.app c).toFunctor.mapIso ((Cat.Hom.toNatIso (S.toPseudofunctor.mapComp f g)).app x)
  refine e.eq_comp_inv.mp ?_
  simp only [iterSquare, Iso.trans_hom, Category.assoc]
  exact t.naturality_comp_inv_app f g x

private lemma span_square {C : Type*} [Category* C] {s t s₁ s₂ t₁ t₂ : C}
    (e : s ⟶ t) (a₁ : s ≅ s₁) (a₂ : s ≅ s₂) (b₁ : t ≅ t₁) (b₂ : t ≅ t₂)
    (r₁ : s₁ ⟶ t₁) (r₂ : s₂ ⟶ t₂) (w₁ : e ≫ b₁.hom = a₁.hom ≫ r₁)
    (w₂ : e ≫ b₂.hom = a₂.hom ≫ r₂) : r₁ ≫ b₁.inv ≫ b₂.hom = (a₁.inv ≫ a₂.hom) ≫ r₂ := by
  rw [Category.assoc]
  apply a₁.eq_inv_comp.mpr
  rw [← Category.assoc, ← w₁, Category.assoc, Iso.hom_inv_id_assoc, w₂]

/-- The two iterated base-change comparisons intertwine the canonical overlap maps. -/
lemma iterSquare_descent {ι : Type v} {U : Over X} {V : ι → Over X} (p : ∀ i, V i ⟶ U)
    (x : S.Fibre U) {Y : Over X} (q : Y ⟶ U) {i j : ι} (a : Y ⟶ V i) (b : Y ⟶ V j)
    (ha : a ≫ p i = q) (hb : b ≫ p j = q) :
    (iterSquare t (p i).op.toLoc a.op.toLoc x).hom ≫ (component t Y).map
        (((S.toPseudofunctor.toDescentData p).obj x).hom q a b ha hb) =
      (((S'.toPseudofunctor.toDescentData p).obj ((component t U).obj x)).hom q a b ha hb) ≫
        (iterSquare t (p j).op.toLoc b.op.toLoc x).hom := by
  let A (L : RelativeStack X) {i : ι} (a : Y ⟶ V i) (ha : a ≫ p i = q) := Cat.Hom.toNatIso
    (L.toPseudofunctor.mapComp' (p i).op.toLoc a.op.toLoc q.op.toLoc
      (congrArg (fun k : Y ⟶ U ↦ k.op.toLoc) ha))
  let T := component t Y
  have w := span_square ((baseSquare t q.op.toLoc).hom.app x)
    ((A S' a ha).app ((component t U).obj x)) ((A S' b hb).app ((component t U).obj x))
    (T.mapIso ((A S a ha).app x)) (T.mapIso ((A S b hb).app x)) _ _
    (iterSquare_comp t (p i).op.toLoc a.op.toLoc q.op.toLoc (congrArg (fun k ↦ k.op.toLoc) ha) x)
    (iterSquare_comp t (p j).op.toLoc b.op.toLoc q.op.toLoc (congrArg (fun k ↦ k.op.toLoc) hb) x)
  change _ ≫ T.map (((A S a ha).app x).inv ≫ ((A S b hb).app x).hom) = _
  rw [Functor.map_comp]
  exact w

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
