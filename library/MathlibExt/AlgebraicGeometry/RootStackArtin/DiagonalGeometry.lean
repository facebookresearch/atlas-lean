/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootDiagonalGlue
public import MathlibExt.AlgebraicGeometry.RootStackArtin.SchemeSpaceComparison
public import MathlibExt.AlgebraicGeometry.RootStackArtin.PointComparison

/-!
# Scheme-representability of the root diagonal

Transport the glued isomorphism scheme to the native iterated slice and pass to its
identity-relation presentation as an algebraic space.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace DiagonalGeometry
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry GeneralStackGeometry Opposite
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)

/-- Representability is transported back along an equivalence of indexing categories. -/
def transport {C D : Type*} [Category.{u} C] [Category.{u} D] (e : C ≌ D) (F : Cᵒᵖ ⥤ Type u)
    {P : D} (r : (e.inverse.op ⋙ F).RepresentableBy P) : F.RepresentableBy (e.inverse.obj P) :=
  Functor.representableByEquiv.symm ((e.toAdjunction.compYonedaIso.app P) ≪≫
    Functor.isoWhiskerLeft e.functor.op (Functor.representableByEquiv r) ≪≫
    Functor.isoWhiskerRight (NatIso.op e.unitIso) F ≪≫ F.leftUnitor)

/-- The root-isomorphism presheaf on the native iterated slice is represented by a scheme. -/
theorem isoRepresentable (T : Over X) (x y : R.toRelativeStack.Fibre T) :
    (R.pseudofunctor.presheafHom x y).IsRepresentable := by
  obtain ⟨P, ⟨r⟩⟩ := RootDiagonal.diag_rep R x y
  exact ⟨_, ⟨transport T.iteratedSliceEquiv (R.pseudofunctor.presheafHom x y) r⟩⟩

/-- The actual relative root stack has representable diagonal, in the presentation-based API. -/
theorem diagonal : R.toRelativeStack.HasRepresentableDiagonal := by
  intro T x y
  obtain ⟨P, ⟨r⟩⟩ := isoRepresentable R T x y
  exact ⟨SchemeSpaceComparison.space (T.iteratedSliceForward.obj P),
    ⟨(SchemeSpaceComparison.iteratedSpaceIso P).symm ≪≫
    Functor.isoWhiskerRight (Functor.representableByEquiv r) _⟩⟩

/-- Every pair of points of the given root stack has scheme-representable comparison presheaf. -/
theorem pointRepresentable {U T : Over X} (x : R.toRelativeStack.Fibre U)
    (y : R.toRelativeStack.Fibre T) :
    (pointComparisonPresheaf R.pseudofunctor x y).IsRepresentable := by
  let a := (R.pseudofunctor.map (prod.fst (X := U) (Y := T)).op.toLoc).toFunctor.obj x
  let b := (R.pseudofunctor.map (prod.snd (X := U) (Y := T)).op.toLoc).toFunctor.obj y
  obtain ⟨Q, ⟨r⟩⟩ := isoRepresentable R (U ⨯ T) a b
  exact ⟨_, ⟨PointComparison.comparisonRepresentableBy R.pseudofunctor x y Q r⟩⟩

end DiagonalGeometry
end AlgebraicGeometry.RootStackArtin
