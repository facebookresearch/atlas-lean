/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.ComponentDescent

/-!
# Coordinates over the slice projection

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k` and an action
`r : H →* Equiv.Perm (Fin n)`, a test point in `P` has one linear evaluation map for each index.
Points with the same image in the quotient have canonically identified source modules.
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

/-- Multiplication by a global function on the structure sheaf. -/
public abbrev scalarEnd (T : Scheme.{0}) (z : Γ(T, ⊤)) :
    structureModule T ⟶ structureModule T := topSectionHom T (structureModule T) z

private lemma scalarEnd_apply {T : Scheme.{0}} (z : Γ(T, ⊤)) (U : T.Opens) (x : Γ(T, U)) :
    (scalarEnd T z).app U x = T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op z * x :=
  mul_comm x _

/-- The section action of a global scalar on the whole scheme. -/
public lemma scalarEnd_top {T : Scheme.{0}} (z x : Γ(T, ⊤)) : (scalarEnd T z).app ⊤ x = z * x := by
  rw [scalarEnd_apply, show (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
    T.presheaf.map_id]
  rfl

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- A pulled coordinate with its domain indexed by the original map in the slice. -/
@[expose] public def coordinateMap {T : Over (Spec (.of k))} (u : T ⟶ P.total.scheme) (j : Fin n) :
    (Scheme.Modules.pullback (u ≫ P.projection).left).obj (invariantModule P r) ⟶
      structureModule T.left :=
  pullCoord P.projection.left u.left (invariantCoordinate P r j)

/-- Transport of the pulled-back module between points with the same quotient image. -/
@[expose] public def along {T : Over (Spec (.of k))} {u w : T ⟶ P.total.scheme}
    (hw : w ≫ P.projection = u ≫ P.projection) :
    (Scheme.Modules.pullback (u ≫ P.projection).left).obj (invariantModule P r) ⟶
      (Scheme.Modules.pullback (w ≫ P.projection).left).obj (invariantModule P r) :=
  (Scheme.Modules.pullbackCongr (congrArg Over.Hom.left hw).symm).hom.app _

omit [Fintype H] in
/-- On a base open, the adjoint of a weighted test coordinate restricts both the weight and
the coordinate to the inverse image of that open. -/
public lemma weightedCoordinate_app {T : Over (Spec (.of k))} (u : T ⟶ P.total.scheme)
    (j : Fin n) (z : Γ(T.left, ⊤)) (U : P.base.scheme.left.Opens) (m : sections P r U) :
    let q := (u ≫ P.projection).left
    ((pullbackPushforwardAdjunction q).homEquiv _ _
      (coordinateMap P r u j ≫ scalarEnd T.left z)).app U m =
      T.left.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op z *
        u.left.appLE (V P U) (q ⁻¹ᵁ U) le_rfl (coords P r U m j) := by
  intro q
  let A := pullbackPushforwardAdjunction q
  let a := coordinateMap P r u j
  let c := scalarEnd T.left z
  have R : (A.homEquiv _ _ a).app U m =
      u.left.appLE (V P U) (q ⁻¹ᵁ U) le_rfl (coords P r U m j) :=
    adj_transport_apply P.projection.left u.left (invariantCoordinate P r j) q rfl U m
  refine (congrArg (fun f : invariantModule P r ⟶ (Scheme.Modules.pushforward q).obj
    (structureModule T.left) ↦ f.app U m) (A.homEquiv_naturality_right a c)).trans ?_
  change (scalarEnd T.left z).app (q ⁻¹ᵁ U) ((A.homEquiv _ _ a).app U m) = _
  rw [R, scalarEnd_apply]

/-- A map out of the pulled-back module is a weighted sum of coordinates if its adjoint
has that value on every affine open of the quotient. -/
public lemma eq_weightedSum {T : Over (Spec (.of k))} (u : T ⟶ P.total.scheme)
    (indices : H → Fin n) (z : H → Γ(T.left, ⊤))
    (f : (Scheme.Modules.pullback (u ≫ P.projection).left).obj (invariantModule P r) ⟶
      structureModule T.left)
    (hf : ∀ U (_hU : IsAffineOpen U) (m : sections P r U),
      let q := (u ≫ P.projection).left
      ((pullbackPushforwardAdjunction q).homEquiv _ _ f).app U m =
        ∑ h : H, T.left.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op (z h) *
          u.left.appLE (V P U) (q ⁻¹ᵁ U) le_rfl (coords P r U m (indices h))) :
    f = ∑ h : H, coordinateMap P r u (indices h) ≫ scalarEnd T.left (z h) := by
  let A := pullbackPushforwardAdjunction (u ≫ P.projection).left
  apply (A.homEquiv _ _).injective
  rw [← Adjunction.homAddEquiv_apply A _ _ (∑ h : H, _), map_sum]
  apply affine_hom_ext
  intro U hU m
  rw [app_sum]
  exact (hf U hU m).trans (Finset.sum_congr rfl fun h _ ↦
    (weightedCoordinate_app P r u (indices h) (z h) U m).symm)

end MotivicPermutationDescent
