/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.DegradeAndFireSynchrony
import Mathlib.Tactic.NormNum

/-!
# Tests for the delay-dependent stability of synchrony
-/

open WantedExt.Biology.DegradeAndFireSynchronyWanted Filter Topology

-- Four is above the upper endpoint 8/3, but the scalar iterates still converge.
example : ∃ p < (4 : ℝ), Tendsto (fun k : ℕ => (F1 2 1 (1 / 4) 0)^[k] 4) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := (delay_dependent_stability_of_synchrony 2 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 0
      (by norm_num [Set.mem_Ico]) (by norm_num [Rtau, nutau])
  exact ⟨p, hp.1.2.trans_lt (by norm_num [Ahigh, Rtau, nutau]),
    hp.2.2.1 4 (by norm_num [Alow])⟩

-- The smallest population is admissible and fixed at zero delay, but not asymptotically stable.
example : ∃ p, syncFP 0 p ∈ sectionSet 2 1 (1 / 4) 0 0 ∧
    Function.IsFixedPt (returnMap 2 1 (1 / 4) 0 0) (syncFP 0 p) ∧
    ¬ IsLocallyAsymptoticallyStable (returnMap 2 1 (1 / 4) 0 0) (syncFP 0 p)
      (sectionSet 2 1 (1 / 4) 0 0) := by
  obtain ⟨p, _, H⟩ := ((delay_dependent_stability_of_synchrony 2 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)).1
  exact ⟨p, (H 0).1, (H 0).2.1, fun hs => (H 0).2.2 hs.1⟩

-- One positive delay and one scalar fixed point work for populations of size two and five.
example : ∃ τ > 0, ∃ p,
    IsLocallyAttracting (returnMap 2 1 (1 / 4) τ 0) (syncFP 0 p) (sectionSet 2 1 (1 / 4) τ 0) ∧
    IsLocallyAttracting (returnMap 2 1 (1 / 4) τ 3) (syncFP 3 p) (sectionSet 2 1 (1 / 4) τ 3) := by
  obtain ⟨τ₀, hτ₀, _, H⟩ := ((delay_dependent_stability_of_synchrony 2 1 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)).2
  obtain ⟨_, p, _, hs⟩ := H (τ₀ / 2) ⟨half_pos hτ₀, half_lt_self hτ₀⟩
  exact ⟨τ₀ / 2, half_pos hτ₀, p, (hs 0).2.2.2, (hs 3).2.2.2⟩
