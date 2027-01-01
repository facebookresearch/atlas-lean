/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.CoordinateMaps

/-!
# Equivariance of the pulled coordinate maps

Let `P` be a finite constant `H`-torsor over a smooth quotient over a field `k`, with
`r : H →* Equiv.Perm (Fin n)`. On any test scheme, the coordinate map at a translated point
is the idempotent-weighted sum of the original coordinate maps indexed by `r(h)⁻¹`.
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
open _root_.AlgebraicGeometry.Scheme.Modules (pullbackPushforwardAdjunction)
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

private lemma of_affine_coordinates {T : Over (Spec (.of k))} (z : H → Γ(T.left, ⊤))
    (u w : T ⟶ P.total.scheme) (hw : w ≫ P.projection = u ≫ P.projection) (j : Fin n)
    (test : ∀ U (_hU : IsAffineOpen U) (m : sections P r U),
      let Q := (u ≫ P.projection).left ⁻¹ᵁ U
      w.left.appLE (V P U) Q (by change Q ≤ (w ≫ P.projection).left ⁻¹ᵁ U; rw [hw])
        (coords P r U m j) =
        ∑ i : H, T.left.presheaf.map (homOfLE (le_top : Q ≤ ⊤)).op (z i) *
          u.left.appLE (V P U) Q le_rfl (coords P r U m ((r i).symm j))) :
    along P r hw ≫ coordinateMap P r w j =
      ∑ i : H, coordinateMap P r u ((r i).symm j) ≫
        scalarEnd T.left (z i) := by
  let q := (u ≫ P.projection).left
  apply eq_weightedSum P r u (fun i ↦ (r i).symm j) z
  intro U hU m
  exact (adj_transport_apply P.projection.left w.left (invariantCoordinate P r j) q
    (congrArg Over.Hom.left hw).symm U m).trans (test U hU m)

/-- Transport of the evaluated coordinate along the action on a test point. -/
public lemma descent_morphism {T : Over (Spec (.of k))} (g : T ⟶ constantScheme (H := H))
    (u : T ⟶ P.total.scheme) (j : Fin n) :
    along P r (P.actPoint_projection T g u) ≫ coordinateMap P r (P.actPoint T g u) j =
      ∑ h : H, coordinateMap P r u ((r h).symm j) ≫
        scalarEnd T.left (componentCoordinate T g h) :=
  of_affine_coordinates P r (componentCoordinate T g) u _ (P.actPoint_projection T g u) j
    (fun U hU m ↦ test_descent P r g u U hU m j _ le_rfl _)

end MotivicPermutationDescent
