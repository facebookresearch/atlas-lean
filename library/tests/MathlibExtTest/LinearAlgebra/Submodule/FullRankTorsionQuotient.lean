/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Submodule.FullRankTorsionQuotient
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open Module Submodule

namespace MathlibExtTest.LinearAlgebra.Submodule.FullRankTorsionQuotient

/-- The submodule `2ℤ` of `ℤ` has a torsion quotient, hence full rank. -/
example : finrank ℤ (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ) = finrank ℤ ℤ :=
  (finrank_eq_finrank_iff_torsion_quotient_eq_top (Ideal.span {(2 : ℤ)} : Submodule ℤ ℤ)).2.2
    fun x => ⟨2, two_ne_zero, Ideal.mul_mem_right x _ (Ideal.subset_span rfl)⟩

/-- The zero submodule of `ℤ` has rank `0 ≠ 1`, so `ℤ ⧸ ⊥` is not torsion. -/
example : torsion ℤ (ℤ ⧸ (⊥ : Submodule ℤ ℤ)) ≠ ⊤ := fun h => by
  have := (finrank_eq_finrank_iff_torsion_quotient_eq_top (⊥ : Submodule ℤ ℤ)).1.2 h
  simp at this

/-- In `ℤ²` the line spanned by `(1, 0)` misses every nonzero multiple of `(0, 1)`, so it does not
have full rank. -/
example : finrank ℤ (span ℤ {((1 : ℤ), (0 : ℤ))}) ≠ finrank ℤ (ℤ × ℤ) := fun h => by
  obtain ⟨a, ha, hmem⟩ :=
    (finrank_eq_finrank_iff_torsion_quotient_eq_top (span ℤ {((1 : ℤ), (0 : ℤ))})).2.1 h (0, 1)
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
  have h2 := congrArg Prod.snd hc
  simp at h2
  exact ha h2.symm

end MathlibExtTest.LinearAlgebra.Submodule.FullRankTorsionQuotient
