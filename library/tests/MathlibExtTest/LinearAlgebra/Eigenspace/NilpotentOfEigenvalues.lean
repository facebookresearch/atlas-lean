/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.NilpotentOfEigenvalues
public import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace MathlibExtTest.LinearAlgebra.Eigenspace.NilpotentOfEigenvalues

open Module Polynomial

-- Over an algebraically closed field the caller need not supply splitting data.
example {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (h : ∀ μ ≠ 0, ¬ T.HasEigenvalue μ) :
    ∃ n : ℕ, T ^ n = 0 :=
  T.isNilpotent_of_splits_of_forall_eigenvalue_eq_zero (IsAlgClosed.splits _) fun μ hμ ↦
    Classical.byContradiction fun hn ↦ h μ hn hμ

-- A split quadratic characteristic polynomial suffices even over the rational field.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (T : End ℚ V)
    (hc : T.charpoly = X ^ 2) : IsNilpotent T := by
  apply T.isNilpotent_of_splits_of_forall_eigenvalue_eq_zero (hc ▸ Splits.X_pow 2)
  intro μ hμ
  have hz := (T.hasEigenvalue_iff_isRoot_charpoly μ).mp hμ
  simpa [hc, IsRoot.def] using hz

end MathlibExtTest.LinearAlgebra.Eigenspace.NilpotentOfEigenvalues
