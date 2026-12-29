/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CurveAdeles.Residue
import Mathlib.Tactic

/-!
# Residues of logarithmic differentials

The residue theorem and the formula for the residues of the logarithmic differentials of an idele
show that the degree of a constant idele vanishes in `k`. In characteristic zero the formula gives a
nonzero residue for every idele of nonzero degree. Differentials `f df` and differentials of
elements of `O x` have no residue at `x`.
-/

open CurveAdeles KaehlerDifferential

namespace MathlibExtTest.AlgebraicGeometry.CurveAdeles.Residue

variable {k K X : Type*} [Field k] [Field K] [Algebra k K] {O : X → Subalgebra k K}
  (H : IsAdelic O)
include H

private theorem degree_eq_zero_of_constant (g : K) (a : (adeles O)ˣ)
    (ha : ∀ x, (a : adeles O).1 x = g) : ((H.degree a).toAdd : k) = 0 := by
  classical
  obtain ⟨S, hS⟩ := H.exists_sum_residue_dlog_eq a
  obtain ⟨T, hT⟩ := H.exists_sum_residue_eq_zero (g⁻¹ • D k K g)
  have h := hS (S ∪ T) Finset.subset_union_left
  simp only [ha] at h
  rw [hT _ Finset.subset_union_right] at h
  simpa using h.symm

private theorem exists_residue_ne_zero [CharZero k] (a : (adeles O)ˣ) (ha : H.degree a ≠ 1) :
    ∃ x, H.residue x (((a : adeles O).1 x)⁻¹ • D k K ((a : adeles O).1 x)) ≠ 0 := by
  by_contra! h
  obtain ⟨S, hS⟩ := H.exists_sum_residue_dlog_eq a
  have h1 := hS S subset_rfl
  rw [Finset.sum_eq_zero fun x _ ↦ h x, eq_comm, neg_eq_zero, Int.cast_eq_zero] at h1
  exact ha (Multiplicative.toAdd.injective h1)

/-- The commutator of an endomorphism with itself vanishes, so `f df` has no residue, in any
characteristic. -/
private theorem residue_smul_D_self (x : X) (π : K →ₗ[k] O x) (hπ : ∀ a : O x, π a = a) (f : K) :
    H.residue x (f • D k K f) = 0 := by
  rw [H.residue_smul_D_eq_finiteRangeTrace x π hπ, sub_self, LinearMap.finiteRangeTrace_zero]

private theorem residue_D_of_mem {x : X} {g : K} (hg : g ∈ O x) : H.residue x (D k K g) = 0 :=
  H.residue_of_mem_regularForms (D_mem_regularForms hg)

end MathlibExtTest.AlgebraicGeometry.CurveAdeles.Residue
