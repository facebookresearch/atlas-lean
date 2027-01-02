/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Translation

/-! # Commutator factorization at radius two -/

open MathlibExt.Topology.Manifold.SphereSimplicity
open scoped commutatorElement

example (f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hf : ∀ x, 2 ≤ ‖x‖ → f x = x) :
    ∃ F T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), dist (F 0) 0 ≤ 4 ∧ dist (T 0) 0 ≤ 8 ∧ ⁅F, T⁆ = f := by
  obtain ⟨F, T, hF, hT, he⟩ := translate_commutator (by grind) f hf
  exact ⟨F, T, (hF 0).trans (by grind), (hT 0).trans (by grind), he⟩
