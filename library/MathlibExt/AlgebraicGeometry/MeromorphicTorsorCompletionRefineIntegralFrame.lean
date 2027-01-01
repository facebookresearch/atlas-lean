/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicCompletionRefinements

/-!
# Integral frames on refined pole charts

An integral frame restricts along a pole-chart refinement, with its values fixed on every test.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticTorsorPullbacks AnalyticBundlePrestackModels
open AnalyticBundleModifications AnalyticMeromorphicCoordinates MeromorphicCompletionRefinements

/-- Refinement of an integral frame: for a prime $p$, a group scheme $G$ over a field $E$ with
torsor descent `H`, a map $d : D \to X$ of $E$-spaces with a puncture `U`, a refinement $r$ of a
pole chart `Q` by a pole chart `Q'` at `U`, a $G$-bundle $N$ on $X$ and an integral frame `f` of $N$
over `Q`: an integral frame of $N$ over `Q'` whose value on every test of `Q'` is the value of `f`
on the same test regarded over `Q` through $r$. -/
public def refineIntegralFrame (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    (H : ∀ V : ESpace p E, GroupDescent p E G V)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (Q Q' : PoleChart p E d U) (r : PoleRefinement p E d U Q Q')
    (N : Bundles p E G H X) (f : IntegralFrame p E G H d U Q N) :
    RefinedFrame p E d U Q Q' r G H N f := by
  let A := (bundleActions p E G H X).obj N
  let pull := actionPullback p E G r.map (H Q.space) (H Q'.space)
  let B := (actionPullback p E G Q'.map (H X) (H Q'.space)).obj A
  let C := pull.obj ((actionPullback p E G Q.map (H X) (H Q.space)).obj A)
  let tests : Over.map r.map ⋙ Over.map Q.map ≅ Over.map Q'.map :=
    NatIso.ofComponents (fun T ↦ eqToIso (sourceTestEquality p E d U Q Q' r T)) (by
      intro T W u
      apply Over.OverMorphism.ext
      simp [Over.eqToHom_left])
  let e : B.sheaf ≅ C.sheaf :=
    ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op tests) A.sheaf.obj)
  have equiv {T : ESpace p E} {a b : T ⟶ X} (h : a = b)
      (x : A.sheaf.obj.obj (op (Over.mk b))) (g : (pointGroups p E G).obj (op T)) :
      A.sheaf.obj.map (eqToHom (congrArg Over.mk h)).op (A.action.app (op (Over.mk b)) (x, g)) =
        A.action.app (op (Over.mk a))
          (A.sheaf.obj.map (eqToHom (congrArg Over.mk h)).op x, g) := by
    subst b
    simp
  have square (T : Over Q'.space) : (T.hom ≫ r.map) ≫ Q.map = T.hom ≫ Q'.map := by
    rw [Category.assoc, r.square]
  let comparison : B ≅ C :=
    { hom := ⟨e.hom, fun T ↦ equiv (square T.unop)⟩
      inv := ⟨e.inv, fun T ↦ equiv (square T.unop).symm⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id }
  exact ⟨comparison ≪≫ pull.mapIso f, fun _ _ ↦ rfl⟩

end WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion
