/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.PointComparison
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Base change for two-point comparisons

A scheme representing the diagonal over the product of the two bases pulls back to the
corresponding diagonal model for a pair of chart maps. Projecting to the second base
represents the point comparison.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace ComparisonPatch
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry.GeneralStackGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat PointComparison
universe u
variable {D : Type (u + 1)} [Category.{u} D]
  (F : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{u, u + 1})
/-- Isomorphic choices of fibre objects give naturally isomorphic Hom presheaves. -/
def isomPresheafCongr {S : D} {x x' y y' : fib F S} (e : x ≅ x') (f : y ≅ y') :
    F.presheafHom x y ≅ F.presheafHom x' y' := by
  refine NatIso.ofComponents (fun V ↦ (((pb F V.unop.hom).mapIso e).homCongr
    ((pb F V.unop.hom).mapIso f)).toIso) ?_
  intro V W a
  apply ConcreteCategory.hom_ext
  intro z
  change (pb F W.unop.hom).map e.inv ≫ pullHom z a.unop.left W.unop.hom W.unop.hom ≫
    (pb F W.unop.hom).map f.hom =
    pullHom ((pb F V.unop.hom).map e.inv ≫ z ≫ (pb F V.unop.hom).map f.hom)
      a.unop.left W.unop.hom W.unop.hom
  simp only [pullHom, Functor.map_comp, Category.assoc, pb]
  rw [F.mapComp'_hom_naturality_assoc, F.mapComp'_inv_naturality]

variable [HasBinaryProducts D] [HasPullbacks D]
variable {U T U' T' : D} (i : U' ⟶ U) (j : T' ⟶ T)
variable (w : fib F U) (y : fib F T)
/-- The two ways of reindexing across a commuting square are isomorphic. -/
def reindexIso {A B C E : D} (p : B ⟶ A) (q : E ⟶ B) (s : C ⟶ A) (t : E ⟶ C) (h : q ≫ p
    = t ≫ s)
    (x : fib F A) : (pb F q).obj ((pb F p).obj x) ≅ (pb F t).obj ((pb F s).obj x) :=
  ((Cat.Hom.toNatIso (F.mapComp p.op.toLoc q.op.toLoc)).app x).symm ≪≫
    (Cat.Hom.toNatIso (F.mapComp' s.op.toLoc t.op.toLoc (q ≫ p).op.toLoc
      (congrArg (fun a : E ⟶ A ↦ a.op.toLoc) h.symm))).app x

/-- Base change of the scheme representing the diagonal along the two open chart maps. -/
def patchHom {x' : fib F U'} (e : (pb F i).obj w ≅ x') {Q : Over (U ⨯ T)} (rep :
    (diagonal F w y).RepresentableBy Q) :
    (diagonal F x' ((pb F j).obj y)).RepresentableBy ((Over.pullback (prod.map i j)).obj Q) := by
  let h := prod.map i j
  let z := (pb F (prod.fst (X := U) (Y := T))).obj w
  let t := (pb F (prod.snd (X := U) (Y := T))).obj y
  let ex := reindexIso F (prod.fst (X := U) (Y := T)) h i prod.fst (prod.map_fst i j) w ≪≫
    (pb F prod.fst).mapIso e
  let ey := reindexIso F (prod.snd (X := U) (Y := T)) h j prod.snd (prod.map_snd i j) y
  let r : ((Over.map h).op ⋙ diagonal F w y).RepresentableBy ((Over.pullback h).obj Q) :=
    Functor.representableByEquiv.symm (((Over.mapPullbackAdj h).compYonedaIso.app Q) ≪≫
      Functor.isoWhiskerLeft _ (Functor.representableByEquiv rep))
  exact r.ofIso (F.overMapCompPresheafHomIso z t h ≪≫ isomPresheafCongr F ex ey)

/-- The same base-changed scheme, projected to `T'`, is the comparison fibre over the test chart. -/
def patchRep {x' : fib F U'} (e : (pb F i).obj w ≅ x') {Q : Over (U ⨯ T)} (rep :
    (diagonal F w y).RepresentableBy Q) :
    (pointComparisonPresheaf F x' ((pb F j).obj y)).RepresentableBy
      ((Over.map prod.snd).obj ((Over.pullback (prod.map i j)).obj Q)) :=
  PointComparison.comparisonRepresentableBy F x' ((pb F j).obj y) _ (patchHom F i j w y e rep)

end ComparisonPatch
end AlgebraicGeometry.RootStackArtin
