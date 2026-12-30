/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinarySignPathInnovations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Matrix

example {n : ℕ} (q : Fin (n+1) → ℝ) (hr : q 0 = 0) (bd : ∀ i, |q i| ≤ 1)
    (k : Fin n) (deterministic : q k.succ=1 ∨ q k.succ= -1) :
    let p := fun z : BoolCube (n+1) => ∏ i,(1+q i*cubeVal (z i))/2
    let X := fun i : Fin (n+1) => cubeChi (n+1) (Iic i)
    Matrix.det (fun i j => ∑ z,p z*(X i z*X j z))=0 := by
  intro p X
  rw [(binary_sign_path_innovations q hr bd).2.2.2.2.2]
  apply prod_eq_zero (mem_univ k); rcases deterministic with e|e <;> norm_num [e]
