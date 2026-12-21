/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BackwardInductionTraversal

open MathlibExt.GameTheory MathlibExt.GameTheory.PerfectInfoGame

-- A root with three terminal actions costs at most seven unit operations.
example (p : Unit) (v : Fin 3 → Unit → ℝ) :
    (Traversal.evaluate (.node p fun i : Fin 3 => .leaf (v i))).2 ≤ 7 := by
  have h := (Traversal.evaluate_spec (.node p fun i : Fin 3 => .leaf (v i))).2
  simp [Traversal.nodes] at h
  omega
