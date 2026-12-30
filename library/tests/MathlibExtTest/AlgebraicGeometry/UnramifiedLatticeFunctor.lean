/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.UnramifiedLatticeFunctor
public import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Extending the rank-one standard Witt lattice along the diagonal of `𝔽₂`

The Teichmüller lift of `(1, 0)` lies outside the image of the Witt map induced by the diagonal
`𝔽₂ → 𝔽₂ × 𝔽₂`, but the vector with this localized coordinate belongs to the extended rank-one
standard lattice.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization
open MathlibExt.LinearAlgebra.LocalizedLattices
open WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons

noncomputable section

private abbrev k := ZMod 2

private def source : PerfectAlgebra 2 k :=
  ⟨CommAlgCat.of k k, CharP.cast_eq_zero k 2, PerfectRing.bijective_frobenius⟩

private def target : PerfectAlgebra 2 k :=
  ⟨CommAlgCat.of k (k × k), CharP.cast_eq_zero (k × k) 2, PerfectRing.bijective_frobenius⟩

private def diagonal : source ⟶ target :=
  ⟨CommAlgCat.ofHom (Algebra.ofId k (k × k))⟩

private def model := unramifiedLatticeFunctor 2 k PerfectRing.bijective_frobenius 1

private def sourceLattice := model.comparison.lattice source (model.matrix.standard source)

/-- The diagonal Witt map on `ZMod 2` omits the Teichmüller lift of `(1, 0)`. -/
public theorem MathlibExtTest.teichmuller_one_zero_notMem_diagonal_range :
    WittVector.teichmuller 2 ((1, 0) : ZMod 2 × ZMod 2) ∉
      Set.range (WittVector.map (Algebra.ofId (ZMod 2) (ZMod 2 × ZMod 2)).toRingHom) := by
  rintro ⟨x, hx⟩
  have h := congrArg (fun w : WittVector 2 (k × k) ↦ w.coeff 0) hx
  change (x.coeff 0, x.coeff 0) = ((1, 0) : k × k) at h
  exact (one_ne_zero : (1 : k) ≠ 0) ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))

-- Extending scalars adds the Teichmüller lift of the target idempotent `(1,0)`.
example : (fun _ : Fin 1 ↦ algebraMap (WittVector 2 target.obj) _
      (WittVector.teichmuller 2 ((1, 0) : k × k))) ∈
    ((model.functor.map diagonal (ULift.up sourceLattice)).down).module := by
  change _ ∈ (model.comparison.lattice target (model.extension.map diagonal
    ((model.comparison.lattice source).symm (model.comparison.lattice source
      (model.matrix.standard source))))).module
  rw [Equiv.symm_apply_apply, model.matrix.standard_naturality]
  have hb : IsBoundedBy _ _ _ (model.matrix.standard target) 0 := by
    simp [IsBoundedBy, model.matrix.standard_image]
  rw [boundedZero_eq _ _ _ _ ((model.comparison.bounds target _ 0).mp hb)]
  exact ⟨fun _ ↦ WittVector.teichmuller 2 ((1, 0) : k × k), rfl⟩
