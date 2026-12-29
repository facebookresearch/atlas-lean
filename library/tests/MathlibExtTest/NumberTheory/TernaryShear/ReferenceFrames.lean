/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.ReferenceFrames

/-! # A fixed reference in the original coordinates -/

open MathlibExt.NumberTheory.TernaryShear Filter Topology

example {A : Mat} {Δ ε : ℝ} (d : ReducedTail A Δ) (ha : Transverse A)
    (hg : RestrictedGap ε A) (hd : 0 < Δ) (he : 0 < ε) :
    ∃ y ∈ frames Δ ε, ∃ r : ℕ → Mat, d.Reference ε r ∧
      ∀ᶠ i in atTop, pull (form (r i)) (basis (d.change i)⁻¹) = form y := by
  obtain ⟨r, hr⟩ := d.reference_exists ha hg
  obtain ⟨y, hy, h⟩ := hr.fixed hd he
  refine ⟨y, hy, r, hr, ?_⟩
  filter_upwards [h] with i hi
  rw [hi, ← pull_mul, basis_mul_inv, pull_one]
