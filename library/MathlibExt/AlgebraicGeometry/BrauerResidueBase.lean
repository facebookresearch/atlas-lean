/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerZeroCycles
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Residue fields of zero-points

For a scheme of finite type over a field, the structural map makes the residue field of
each zero-point a finite extension of the ground field. If the ground field is perfect,
the residue field embeds over it into the separable closure of the ground field.
-/

open CategoryTheory
namespace AlgebraicGeometry.BrauerZeroCycles

open IntegerSchemeChow

variable {k : Type} [Field k] (X : FieldScheme k) (x : ZeroPoint X)

/-- Specialize `Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField` to the
residue-field isomorphism of a field. -/
private lemma spec_residueFieldIso (y : Spec (.of k)) :
    Spec.map (Scheme.Spec.residueFieldIsoOfField y).inv =
      (Spec (.of k)).fromSpecResidueField y := by
  have := y.isPrime
  have h : (Ideal.algEquivResidueFieldOfField y.asIdeal).toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap (CommRingCat.of k) y.asIdeal.ResidueField) := by
    ext a
    exact Ideal.algEquivResidueFieldOfField_apply _ _
  rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp]
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← h]
  rfl

/-- At a zero-point of a finite-type scheme over a field, the structural scalar map is finite
by `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`. -/
public theorem residueBaseMap_finite : (residueBaseMap X x).Finite := by
  have hc : IsClosed ({x.val} : Set X.scheme.left) := by
    obtain ⟨n, hn, h⟩ := x.property
    have : n = 0 := by omega
    subst n
    have hm : IsMin x.val := Order.height_eq_zero.mp (by simpa using h)
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    have hy' : y ≤ x.val := specializes_iff_mem_closure.mpr hy
    exact ((show y ⤳ x.val from hm hy').antisymm (show x.val ⤳ y from hy')).eq
  have := isClosed_singleton_iff_isClosedImmersion.mp hc
  let f := X.scheme.hom
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
    X.scheme.left.Γevaluation x.val).hom).Finite
  rw [← f.residueFieldIsoOfField_inv_residueFieldMap, ← IsFinite.SpecMap_iff, Spec.map_comp,
    spec_residueFieldIso, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance

/-- For a finite-type scheme over a perfect field, `IsSepClosed.lift` embeds the residue
field of a zero-point into the base field's separable closure, using the given structure
morphism for the scalar action. -/
public noncomputable def residueEmbedding [PerfectField k] :
    letI := (residueBaseMap X x).toAlgebra
    X.scheme.left.residueField x.val →ₐ[k] SeparableClosure k := by
  letI := (residueBaseMap X x).toAlgebra
  haveI : FiniteDimensional k (X.scheme.left.residueField x.val) := residueBaseMap_finite X x
  exact IsSepClosed.lift

end AlgebraicGeometry.BrauerZeroCycles
