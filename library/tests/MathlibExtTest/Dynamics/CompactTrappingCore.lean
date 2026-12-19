/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.CompactTrappingCore
import Mathlib.Topology.Instances.Real.Lemmas

/-! The identity semiflow retains the entire trapping interval, including its boundary. -/

open Set
open scoped NNReal

example : (⋂ n : ℕ, (Flow.id ℝ≥0 ℝ) (n : ℝ≥0) '' Icc (0 : ℝ) 1) = Icc 0 1 := by
  ext x
  simp [Flow.id, mem_iInter]

example (φ : Flow ℝ≥0 ℝ) : ∀ s, φ s '' (⋂ n : ℕ, φ (n : ℝ≥0) '' (∅ : Set ℝ)) =
    ⋂ n : ℕ, φ (n : ℝ≥0) '' (∅ : Set ℝ) :=
  (φ.compact_invariant_attracting_iInter_nat_image isCompact_empty (fun _ => by simp)).2.1
