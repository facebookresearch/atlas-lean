/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.Equivariance

/-!
# Reading the frame on test sections

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and an action
`r : H →* Equiv.Perm (Fin n)`, the coordinates of the torsor-pullback frame on a section are
the values of the corresponding linear evaluation maps on that section.
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- The invariant sheaf with its canonical torsor-pullback frame. -/
public abbrev pframe : PermutationFrame P n :=
  { module := invariantModule P r, locallyFree := locallyFree P r,
    frame := @asIso _ _ _ _ (frameMap P r) (frame_iso P r) }

private lemma coordinate_eq {T : Over (Spec (.of k))} (u : T ⟶ P.total.scheme) (j : Fin n)
    (s : Γ((Scheme.Modules.pullback (u ≫ P.projection).left).obj (invariantModule P r), ⊤)) :
    (pframe P r).coordinate T u j s = (coordinateMap P r u j).app ⊤ s := by
  have eqn : frameMap P r ≫ freeCoordinate P.total.scheme.left n j = evaluation P r j :=
    fromCoords_coordinate _ _ j
  exact congrArg (fun t : (Scheme.Modules.pullback P.projection.left).obj
    (invariantModule P r) ⟶ structureModule P.total.scheme.left ↦
    (((Scheme.Modules.pullbackComp u.left P.projection.left).inv.app (invariantModule P r) ≫
      (Scheme.Modules.pullback u.left).map t ≫ (pullbackUnit T.left P.total.scheme.left
        u.left).hom).val.app (op ⊤)).hom s) eqn

private lemma apply_weighted {X : Scheme.{0}} {M N : X.Modules} {I : Type} [Fintype I]
    (t : M ⟶ N) (a : N ⟶ structureModule X) (b : I → (M ⟶ structureModule X)) (z : I → Γ(X, ⊤))
    (eqn : t ≫ a = ∑ i, b i ≫ scalarEnd X (z i)) (s : Γ(M, ⊤)) :
    a.app ⊤ (t.app ⊤ s) = ∑ i, z i * (show Γ(X, ⊤) from (b i).app ⊤ s) := by
  refine (congrArg (fun f : M ⟶ structureModule X ↦ f.app ⊤ s) eqn).trans ?_
  refine (app_sum (fun i ↦ b i ≫ scalarEnd X (z i)) ⊤ s).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ scalarEnd_top (z i) ((b i).app ⊤ s)

/-- A transported coordinate equation for sheaf maps gives the corresponding
equation on sections, independently of the proof identifying the quotient maps. -/
public lemma sections_of_morphism {T : Over (Spec (.of k))}
    (g : T ⟶ constantScheme (k := k) (H := H))
    (u w : T ⟶ P.total.scheme) (hw : w ≫ P.projection = u ≫ P.projection)
    (over : (u ≫ P.projection).left = (w ≫ P.projection).left) (j : Fin n)
    (h : along P r hw ≫ coordinateMap P r w j =
      ∑ i : H, coordinateMap P r u ((r i).symm j) ≫ scalarEnd T.left (componentCoordinate T g i))
    (s : Γ((Scheme.Modules.pullback (u ≫ P.projection).left).obj (pframe P r).module, ⊤)) :
    (pframe P r).coordinate T w j
        ((((Scheme.Modules.pullbackCongr
          over).hom.app
            (pframe P r).module).val.app (op ⊤)).hom s) =
      ∑ i : H, componentCoordinate T g i * (pframe P r).coordinate T u ((r i).symm j) s :=
  (coordinate_eq P r w j _).trans ((apply_weighted (along P r hw) (coordinateMap P r w j)
    (fun i ↦ coordinateMap P r u ((r i).symm j)) (componentCoordinate T g) h s).trans
      (Finset.sum_congr rfl fun i _ ↦
        congrArg (fun x : Γ(T.left, ⊤) ↦ componentCoordinate T g i * x)
          (coordinate_eq P r u ((r i).symm j) s).symm))

end MotivicPermutationDescent
