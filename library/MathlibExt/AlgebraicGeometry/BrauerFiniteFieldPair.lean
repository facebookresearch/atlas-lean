/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerCorestriction

/-!
# Separable closures and the fixing subgroup for a finite extension

For a finite extension $L/K$ of fields and a $K$-embedding $\sigma : L \to K^{\mathrm{sep}}$,
the separable closures are isomorphic over $\sigma$. Compatibly, the absolute Galois group of $L$
is isomorphic as a topological group to the open subgroup of finite index fixing $\sigma(L)$
pointwise in the absolute Galois group of $K$.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.AlgebraicGeometry.BrauerCorestriction

/-- Construct the actual finite-field separable-closure and fixing-subgroup dictionary. -/
def source_finite_field_pair (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) :
    FiniteFieldPair K L σ := by
  let f := (separableClosure K (AlgebraicClosure K)).val.comp σ
  letI := f.toAlgebra
  haveI : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : IsAlgClosure L (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  haveI := Algebra.IsSeparable.of_algHom K _ σ
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
  let i : Gal(AlgebraicClosure K/L) ≃* f.fieldRange.fixingSubgroup := {
    toFun g := ⟨g.restrictScalars K, by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨x, rfl⟩
      exact g.commutes x⟩
    invFun g := { g.val.toRingEquiv with
      commutes' := fun x => (f.fieldRange.mem_fixingSubgroup_iff g.val).mp g.property _ ⟨x, rfl⟩ }
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }
  let φ := e.autCongr.trans i
  have hsep := separableClosure.eq_restrictScalars_of_isSeparable K L (AlgebraicClosure K)
  refine {
    closure := e.separableClosure.toRingEquiv.trans
      (IntermediateField.equivOfEq hsep.symm).toRingEquiv
    closure_base := fun a => Subtype.ext (e.commutes a)
    galois := ⟨φ, ?_, ?_⟩
    equivariant := ?_
    finite_cosets := ?_
    open_subgroup := ?_ }
  · let _ := (e.symm.restrictScalars K).toAlgHom.toAlgebra
    have h := (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous
    apply continuous_induced_rng.mpr
    refine h.congr fun g => AlgEquiv.ext fun x => ?_
    change Gal(AlgebraicClosure L/L) at g
    apply e.symm.injective
    change e.symm _ = e.symm (e (g (e.symm x)))
    rw [e.symm_apply_apply]
    exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x
  · apply continuous_of_continuousAt_one φ.symm
    rw [continuousAt_def, map_one]
    intro s hs
    obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff L (AlgebraicClosure L) s).mp hs
    let E := F.map e.toAlgHom
    have : FiniteDimensional L E := (F.equivMap e.toAlgHom).toLinearEquiv.finiteDimensional
    have : FiniteDimensional K (E.restrictScalars K) := FiniteDimensional.trans K L E
    have ho := (E.restrictScalars K).fixingSubgroup_isOpen
    refine Filter.mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds
      (show (1 : f.fieldRange.fixingSubgroup).val ∈ (E.restrictScalars K).fixingSubgroup from
        Subgroup.one_mem _)) ?_
    intro g hg
    apply hsub
    refine (F.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
    change e.symm (g.val (e x)) = x
    rw [((E.restrictScalars K).mem_fixingSubgroup_iff g.val).mp hg (e x) ⟨x, hx, rfl⟩,
      e.symm_apply_apply]
  · intro g u
    change Gal(AlgebraicClosure L/L) at g
    apply Subtype.ext
    change e (g u.val) = e (g (e.symm (e u.val)))
    rw [e.symm_apply_apply]
  · have := σ.equivFieldRange.toLinearEquiv.finiteDimensional
    have heq : f.fieldRange = σ.fieldRange.map
        (IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)) :=
      SetLike.ext' (Set.range_comp (separableClosure K (AlgebraicClosure K)).val σ)
    apply Subgroup.index_ne_zero_iff_finite.mp
    change f.fieldRange.fixingSubgroup.index ≠ 0
    rw [heq, IntermediateField.map_fixingSubgroup_index,
      ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · have := f.equivFieldRange.toLinearEquiv.finiteDimensional
    exact f.fieldRange.fixingSubgroup_isOpen

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
