/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.ReducedTail

/-! # Obtaining a frame with a full gap -/

open MathlibExt.NumberTheory.TernaryShear Set Filter Topology
open scoped Matrix.Norms.Elementwise

local instance : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

example {A : Mat} {Δ ε : ℝ} (hd : 0 < Δ) (hdA : |A.det| = Δ)
    (ha : Transverse A) (he : 0 < ε) (hg : RestrictedGap ε A) :
    (frames Δ ε).Nonempty := by
  obtain ⟨d⟩ := reduce_tail hd hdA ha he hg
  obtain ⟨x, _, φ, hφ, hx⟩ := d.compact.tendsto_subseq d.mem
  exact ⟨x, d.limit ha hg hφ.tendsto_atTop hx⟩
