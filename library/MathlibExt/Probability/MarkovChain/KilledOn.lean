/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs

/-- The transition matrix with all rows and columns indexed by `A` set to zero. -/
@[expose] public protected def Matrix.killedOn {V : Type*} [DecidableEq V] (P : Matrix V V ℝ)
    (A : Finset V) : Matrix V V ℝ :=
  fun y z => if y ∈ A ∨ z ∈ A then 0 else P y z

@[simp] public theorem Matrix.killedOn_apply {V : Type*} [DecidableEq V] (P : Matrix V V ℝ)
    (A : Finset V) (y z : V) : P.killedOn A y z = if y ∈ A ∨ z ∈ A then 0 else P y z := rfl
