/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
import Mathlib.Tactic.Abel

/-!
# Character sums on natural intervals

For a nonprincipal Dirichlet character of positive level and natural numbers `m ≤ n`,
the sum over `(m,n]` is the difference of the cyclic partial sums at `n` and `m`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset DirichletCharacter

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Iterating `DirichletCharacter.partialSum_sub`, the sum on the natural interval
`(m,n]` for a nontrivial Dirichlet character of positive level is the difference of
its two cyclic partial sums when `m ≤ n`. -/
public theorem sum_Ioc_eq_partialSum_sub (hn : χ ≠ 1) {m n : ℕ} (hm : m ≤ n) :
    ∑ a ∈ Ioc m n, χ a = χ.partialSum n - χ.partialSum m := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hv : insert (n + 1) (Ioc m n) = Ioc m (n + 1) := insert_Ioc_right_eq_Ioc_succ h
    rw [← hv, sum_insert (by simp), ih, Nat.cast_succ]
    have he := χ.partialSum_sub hn ((n : ZMod q) + 1)
    rw [add_sub_cancel_right] at he
    rw [← he]
    abel

end MathlibExt.NumberTheory.BoundedTernary
