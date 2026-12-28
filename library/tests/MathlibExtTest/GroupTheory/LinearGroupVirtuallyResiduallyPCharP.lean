/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPCharP

/-!
# Virtual residual `2`-finiteness over the rational function field

The scalar matrix `X • 1` in dimension two has infinite order: no positive power of the
transcendental element `X` is one. Apply the theorem to the cyclic group it generates. Unlike
in a finite matrix group, the trivial subgroup cannot witness the finite-index conclusion.
-/

namespace MathlibExtTest.GroupTheory.LinearGroupVirtuallyResiduallyPCharP

open MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared (IsResiduallyFiniteP)

private abbrev K := RatFunc (ZMod 2)

private noncomputable def dilation : Matrix.GeneralLinearGroup (Fin 2) K :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

example (k : ℕ) (hk : 0 < k) : dilation ^ k ≠ 1 := by
  intro h
  have entry := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) K =>
    (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
  have e : (RatFunc.X : K) ^ k = 1 := by simpa [dilation, Matrix.diagonal_pow] using entry
  exact (RatFunc.transcendental_X (K := ZMod 2)).pow hk (e ▸ isAlgebraic_one)

example : ∃ H : Subgroup (Subgroup.closure {dilation}),
    H.FiniteIndex ∧ IsResiduallyFiniteP 2 H := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hFG : Group.FG (Subgroup.closure {dilation}) := (Subgroup.fg_iff _).mpr
    ⟨{dilation}, rfl, Set.finite_singleton _⟩
  exact charPLinearVirtuallyResiduallyP_holds 2 Nat.prime_two K 2 _ hFG

end MathlibExtTest.GroupTheory.LinearGroupVirtuallyResiduallyPCharP
