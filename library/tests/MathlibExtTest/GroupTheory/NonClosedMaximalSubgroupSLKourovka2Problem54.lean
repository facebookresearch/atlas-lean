/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Testing the algebraically closed case of Kourovka 2.54

Over the complex numbers, and over any algebraically closed field of characteristic zero, some
special linear group has a maximal subgroup such that every proposed system of defining equations
fails on some matrix.
-/

open MathlibExt.GroupTheory.NonClosedMaximalSubgroupSLKourovka2Problem54Wanted

/-- Over any algebraically closed field of characteristic zero, no family of polynomials cuts out
the maximal subgroup. -/
example (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) k),
      IsCoatom M ∧ ∀ P : Set (MvPolynomial (Fin n × Fin n) k),
        ∃ A : Matrix.SpecialLinearGroup (Fin n) k,
          ¬ (A ∈ M ↔ ∀ f ∈ P, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) f = 0) := by
  obtain ⟨n, hn, M, hm, hnc⟩ := algClosedSLHasNonClosedMaximalSubgroup_holds k
  refine ⟨n, hn, M, hm, fun P => ?_⟩
  by_contra! h
  exact hnc ⟨P, Set.ext h⟩

/-- The complex case: a maximal subgroup of some `SL(n, ℂ)` is proper and not Zariski closed,
so not every maximal subgroup is the zero set of polynomials in the matrix entries. -/
example : ∃ n : ℕ, 2 ≤ n ∧ ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ),
    M ≠ ⊤ ∧ (∀ K, M < K → K = ⊤) ∧
      ¬ IsZariskiClosed (M : Set (Matrix.SpecialLinearGroup (Fin n) ℂ)) := by
  obtain ⟨n, hn, M, hm, hnc⟩ := algClosedSLHasNonClosedMaximalSubgroup_holds ℂ
  exact ⟨n, hn, M, hm.1, hm.2, hnc⟩

/-- The maximal subgroup produced over `ℂ` is a proper subset of the special linear group. -/
example : ∃ n : ℕ, 2 ≤ n ∧ ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ),
    IsCoatom M ∧ (M : Set (Matrix.SpecialLinearGroup (Fin n) ℂ)) ≠ Set.univ := by
  obtain ⟨n, hn, M, hm, -⟩ := algClosedSLHasNonClosedMaximalSubgroup_holds ℂ
  refine ⟨n, hn, M, hm, fun h => hm.1 ?_⟩
  exact SetLike.coe_injective (h.trans Subgroup.coe_top.symm)
