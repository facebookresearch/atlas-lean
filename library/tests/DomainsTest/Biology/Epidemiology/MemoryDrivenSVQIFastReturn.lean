/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MemoryDrivenSVQIFastReturn

/-!
# Fast return with a finite memory window

Start with parameters that have two endemic equilibria before the rates are changed. One
positive vaccination sensitivity works for every sufficiently large return rate. In each
updated system nearby histories converge to its unique endemic equilibrium.
-/

namespace DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIFastReturn

open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted
open Filter Set
open scoped Topology

example : ∃ q > 0, ∃ d₀ > 0, ∀ d > d₀,
    ∃ x, (∀ y, IsEndemicEquilibrium { twoEquilibriaParams with δ := d, q₂ := q } y ↔ y = x) ∧
      ∃ ε > 0, ∀ u, IsSolution { twoEquilibriaParams with δ := d, q₂ := q } (uniformKernel 1 1) 2 u →
        (∀ s ≤ 0, dist (u s) x < ε) → Tendsto u atTop (𝓝 x) := by
  have hR : 1 < reproductionNumber twoEquilibriaParams := by
    rw [reproductionNumber_twoEquilibriaParams]; norm_num
  have hf : IsMemoryKernel (uniformKernel 1 1) 2 := by
    convert isMemoryKernel_uniformKernel (T := 1) (L := 1) (by norm_num) (by norm_num) using 1
    norm_num
  obtain ⟨d₀, hd₀, η, hη, h⟩ := exists_isLocallyAsymptoticallyStable_endemic_of_large_δ
    twoEquilibriaParams_admissible hR hf
  refine ⟨η / 2, half_pos hη, d₀, hd₀, ?_⟩
  intro d hd
  obtain ⟨x, hx, _, ha⟩ := h d (η / 2) hd (half_pos hη) (half_lt_self hη)
  refine ⟨x, fun y => ?_, ha⟩
  exact Set.ext_iff.mp hx y

end DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIFastReturn
