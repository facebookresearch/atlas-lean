/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Basic
public import MathlibExt.NumberTheory.JRNumber

public section

/-!
# Tests for the JR-number

The JR-number of the empty set is `⊤`; `0 ≪ 1 ≪ 2`; and `1` is a totally real algebraic number.
The tests use only the public lemmas of the module.
-/

set_option autoImplicit false

open MathlibExt.NumberTheory.JRNumber Polynomial

namespace MathlibExtTest.NumberTheory.JRNumber

/-- The JR-number of the empty set is `⊤`. -/
example : jrNumber ∅ = ⊤ := by
  rw [jrNumber_eq]
  refine iInf_eq_top.2 fun t ↦ iInf_eq_top.2 fun h ↦ absurd h ?_
  rw [Set.eq_empty_of_forall_notMem fun α hα ↦ (mem_jrSlice.1 hα).1]
  exact Set.not_infinite.2 Set.finite_empty

/-- Every conjugate of `1` lies in the open interval `(0, 2)`. -/
theorem conjugatesInIoo_one_two : ConjugatesInIoo 1 2 := by
  refine (conjugatesInIoo_iff 1 2).2 ⟨isAlgebraic_one, fun z hz ↦ ⟨1, ⟨one_pos, one_lt_two⟩, ?_⟩⟩
  rw [minpoly.one, mem_rootSet] at hz
  simpa [sub_eq_zero] using hz.2

/-- `1` is a totally real algebraic number. -/
example : IsTotallyRealAlgebraic 1 :=
  conjugatesInIoo_one_two.isTotallyRealAlgebraic

end MathlibExtTest.NumberTheory.JRNumber
