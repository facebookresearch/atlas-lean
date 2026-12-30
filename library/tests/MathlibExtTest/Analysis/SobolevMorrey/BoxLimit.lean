/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.BoxLimit

/-! # Convergence also applies to one-sided signed kernels. -/

open MeasureTheory Set Filter Topology MathlibExt.Analysis.BoxKernel
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {Ω : Set (E 3)} (hΩ : MeasurableSet Ω) {u : E 3 → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    ∃ K, BoxTest (fun _ => 1) (fun _ => 2) K ∧
      ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun h => avg Ω h K u x) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨K, _, hk, hm, _⟩ := exists_kernel (n := 3) (a := fun _ => 1)
    (b := fun _ => 2) (by intro; norm_num) 4 (by decide)
  exact ⟨K, hk, ae_tendsto_avg hΩ hu hk.1.continuous hk.2.1 hm⟩
