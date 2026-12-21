/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.FiniteExtension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Tests for finite extensions being algebraic and finitely generated

The complex numbers have degree `2` over the reals, so they are algebraic over the reals and
generated over them by a finite set. Every field has degree `1` over itself, so it is generated
over itself by a finite set, and the empty set generates it.
-/

namespace MathlibExtTest.FieldTheory.FiniteExtension

open IntermediateField

-- `ℂ` has degree `2` over `ℝ`: it is algebraic and finitely generated over `ℝ`.
example : Algebra.IsAlgebraic ℝ ℂ ∧ ∃ s : Finset ℂ, adjoin ℝ (s : Set ℂ) = ⊤ :=
  isAlgebraic_and_exists_adjoin_eq_top_of_rank_lt_aleph0
    (by rw [Complex.rank_real_complex]; exact Cardinal.ofNat_lt_aleph0)

-- A field has degree `1` over itself.
example (F : Type*) [Field F] : ∃ s : Finset F, adjoin F (s : Set F) = ⊤ :=
  (isAlgebraic_and_exists_adjoin_eq_top_of_rank_lt_aleph0
    (by rw [Module.rank_self]; exact Cardinal.one_lt_aleph0)).2

-- For `E = F`, the empty set generates: no generators are needed.
example (F : Type*) [Field F] : adjoin F ((∅ : Finset F) : Set F) = ⊤ := by
  rw [Finset.coe_empty, adjoin_empty]
  exact (IntermediateField.bot_eq_top_iff_finrank_eq_one).mpr (Module.finrank_self F)

end MathlibExtTest.FieldTheory.FiniteExtension
