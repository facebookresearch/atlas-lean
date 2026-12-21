/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.UniformContracting
import Mathlib.Analysis.Normed.Group.Basic

/-! # Tests for uniform one-step contraction bounds -/

open scoped NNReal

example {ι X : Type*} [EMetricSpace X] {θ : ℝ≥0} {K : ι → X → X}
    (h : UniformContractingWith θ K) (i : ι) : ContractingWith θ (K i) :=
  ⟨h.1, h.2 i⟩

-- The state set need not be a vector subspace: subtract in the ambient space.
example {E F : Type*} [NormedAddCommGroup E] {C : Set E} {Λ : Set F}
    (θ : ℝ≥0) (K : Λ → C → C) :
    UniformContractingWith θ K ↔ θ < 1 ∧ ∀ i x y,
      ‖(K i x : E) - (K i y : E)‖ ≤ (θ : ℝ) * ‖(x : E) - (y : E)‖ := by
  simp only [UniformContractingWith, lipschitzWith_iff_dist_le_mul, Subtype.dist_eq,
    dist_eq_norm]

example {X : Type*} [EMetricSpace X] (K : Empty → X → X) :
    ¬ UniformContractingWith 1 K :=
  fun h ↦ (lt_irrefl _) h.1
