/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.CanonicalPointClosureJoin
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule

/-!
# Actual Krull Galois transport for the canonical residue closure

The genuine closure algebra isomorphism gives continuous restriction in both
directions. Its original values are conjugation by that same isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v w

open CategoryTheory CategoryTheory.Limits
open scoped Topology

namespace AlgebraicGeometry.Scheme.DerivedSections

attribute [local instance] fieldCanonicalResidueClosureAlgebra
attribute [local instance] fieldCanonicalResidueClosure_isSepClosure
attribute [local instance] IsSepClosure.sep_closed

variable (k : Type u) [Field k] (Ω : Type v) [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

/-- The actual canonical closure isomorphism supplies compatible original field embeddings. -/
def fieldCanonicalClosureFieldMap (x : Spec (.of k)) :
    GaloisUnits.FieldMap k (fieldCanonicalResidueClosure k x) k Ω where
  base := RingHom.id k
  extension := (fieldCanonicalResidueClosureEquiv k Ω x).toRingHom
  comm := by
    apply RingHom.ext
    intro a
    exact (fieldCanonicalResidueClosureEquiv k Ω x).commutes a

/-- Its genuine inverse supplies the reverse original field embeddings. -/
def fieldCanonicalClosureInverseFieldMap (x : Spec (.of k)) :
    GaloisUnits.FieldMap k Ω k (fieldCanonicalResidueClosure k x) where
  base := RingHom.id k
  extension := (fieldCanonicalResidueClosureEquiv k Ω x).symm.toRingHom
  comm := by
    apply RingHom.ext
    intro a
    exact (fieldCanonicalResidueClosureEquiv k Ω x).symm.commutes a

/-- Actual continuous restriction from prescribed Ω automorphisms to canonical-closure
automorphisms. -/
def fieldCanonicalClosureGaloisRestriction (x : Spec (.of k)) :
    Gal(Ω/k) →ₜ* Gal(fieldCanonicalResidueClosure k x/k) :=
  GaloisUnits.FieldMap.restrictContinuous (fieldCanonicalClosureFieldMap k Ω x)

/-- The actual continuous restriction in the reverse closure direction. -/
def fieldCanonicalClosureGaloisRestrictionInv (x : Spec (.of k)) :
    Gal(fieldCanonicalResidueClosure k x/k) →ₜ* Gal(Ω/k) :=
  GaloisUnits.FieldMap.restrictContinuous (fieldCanonicalClosureInverseFieldMap k Ω x)

/-- The restriction has the original conjugation value through the actual closure isomorphism. -/
theorem fieldCanonicalClosureGaloisRestriction_apply (x : Spec (.of k))
    (g : Gal(Ω/k)) (a : fieldCanonicalResidueClosure k x) :
    fieldCanonicalClosureGaloisRestriction k Ω x g a =
      (fieldCanonicalResidueClosureEquiv k Ω x).symm
        (g (fieldCanonicalResidueClosureEquiv k Ω x a)) := by
  apply (fieldCanonicalResidueClosureEquiv k Ω x).injective
  exact (GaloisUnits.FieldMap.restrictHom_comm (fieldCanonicalClosureFieldMap k Ω x) g a).trans
    ((fieldCanonicalResidueClosureEquiv k Ω x).apply_symm_apply _).symm

/-- Reverse restriction has the opposite original conjugation value. -/
theorem fieldCanonicalClosureGaloisRestrictionInv_apply (x : Spec (.of k))
    (g : Gal(fieldCanonicalResidueClosure k x/k)) (a : Ω) :
    fieldCanonicalClosureGaloisRestrictionInv k Ω x g a =
      fieldCanonicalResidueClosureEquiv k Ω x
        (g ((fieldCanonicalResidueClosureEquiv k Ω x).symm a)) := by
  apply (fieldCanonicalResidueClosureEquiv k Ω x).symm.injective
  exact (GaloisUnits.FieldMap.restrictHom_comm
      (fieldCanonicalClosureInverseFieldMap k Ω x) g a).trans
    ((fieldCanonicalResidueClosureEquiv k Ω x).symm_apply_apply _).symm

/-- The two actual Krull restriction maps form a continuous multiplicative equivalence. -/
def fieldCanonicalClosureGaloisEquiv (x : Spec (.of k)) :
    Gal(Ω/k) ≃ₜ* Gal(fieldCanonicalResidueClosure k x/k) where
  toFun := fieldCanonicalClosureGaloisRestriction k Ω x
  invFun := fieldCanonicalClosureGaloisRestrictionInv k Ω x
  left_inv g := by
    apply AlgEquiv.ext
    intro a
    rw [fieldCanonicalClosureGaloisRestrictionInv_apply,
      fieldCanonicalClosureGaloisRestriction_apply]
    simp only [AlgEquiv.apply_symm_apply]
  right_inv g := by
    apply AlgEquiv.ext
    intro a
    rw [fieldCanonicalClosureGaloisRestriction_apply,
      fieldCanonicalClosureGaloisRestrictionInv_apply]
    simp only [AlgEquiv.symm_apply_apply]
  map_mul' := (fieldCanonicalClosureGaloisRestriction k Ω x).map_mul
  continuous_toFun := (fieldCanonicalClosureGaloisRestriction k Ω x).continuous
  continuous_invFun := (fieldCanonicalClosureGaloisRestrictionInv k Ω x).continuous

end AlgebraicGeometry.Scheme.DerivedSections
