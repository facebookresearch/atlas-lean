/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-- The first `n` iterates of the all-ones vector under `A`, starting at power zero,
arranged as columns. -/
@[expose] public noncomputable def Matrix.allOnesKrylov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (n : ℕ) : Matrix ι (Fin n) ℝ :=
  fun i k => ((A ^ k.val).mulVec (fun _ => 1)) i
