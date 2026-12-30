/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Dissipation
import DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The directional estimate at zero tissue density

With unit parameters, `K = h = 1`, and densities `(1/2, 1/2, 0)`, the old and new
proliferating and tissue values agree. The old proliferating derivative still depends on
both other derivatives.
-/

open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open DomainsTest.Biology.CancerGenomics.GoOrGrowHaptotaxis

example : ∃ δ > 0, ∃ C > 0, ∀ x y z : ℝ,
    let Y := 5 / 2 * y - x / 8 + z / 2
    (y ^ 2 - Y ^ 2) / 2 + δ * (x ^ 2 / 4 + y ^ 2 / 2 + z ^ 2 / 2) ≤
      (x + y) * x / 4 + C * (y ^ 2 + 2 * z ^ 2 + Y ^ 2) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := discrete_dissipation P₁ ball1 (fun _ _ => 1) (fun _ _ => 1)
    (d := 1) one_pos (by rw [pBound_one]; norm_num [P₁])
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro x y z Y
  specialize @h 1 1 (1 / 2) (1 / 2) 0 (1 / 2) 0 1 x y z Y z
  rw [pBound_one, vBound_one] at h
  norm_num [Set.mem_Icc, P₁, gradientEnergy] at h
  have hi := h (by unfold Y; ring)
  linarith only [hi]
