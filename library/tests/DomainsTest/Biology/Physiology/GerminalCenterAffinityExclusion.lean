/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.GerminalCenterAffinityExclusion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for germinal-center competitive affinity exclusion

Two clones with maximal division rate `3`, loss rate `1`, clearance rate `1`, consumption
coefficients `1` and affinities `2` and `1`. The tests cover ordered thresholds, no coexistence,
positive, negative and zero single-clone biomass, uniqueness and the forward-trajectory
conclusions for positive initial data.
-/

open WantedExt.Biology.GerminalCenterAffinityExclusionWanted
open Filter
open scoped Topology

namespace DomainsTest.Biology.GerminalCenterAffinityExclusion

private def model (s : ℝ) : Params 2 where
  rhomax := 3
  dB := 1
  SA := s
  dA := 1
  gamma := fun _ => 1
  K := fun i => if i = 0 then 2 else 1

private theorem affinity_pos (s : ℝ) : ∀ i, 0 < (model s).K i := by
  intro i
  fin_cases i <;> norm_num [model]

private theorem affinity_order (s : ℝ) : ∀ i j, i < j → (model s).K j < (model s).K i := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [model] at *

example : breakEven (model 1) 0 = 1 / 4 ∧ breakEven (model 1) 1 = 1 / 2 ∧
    breakEven (model 1) 0 < breakEven (model 1) 1 := by
  have h := competitive_exclusion 0 (model (1)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1)) (affinity_order (1))
  exact ⟨by norm_num [breakEven, model], by norm_num [breakEven, model],
    h.2.1 0 1 (by decide)⟩

example (e : State 2) (he : field (model 1) e = 0) : ¬ (0 < e.1 0 ∧ 0 < e.1 1) := by
  have h := competitive_exclusion 0 (model (1)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1)) (affinity_order (1))
  intro hp
  have hi := h.2.2.1 e he 0 1 hp.1 hp.2
  norm_num at hi

example : field (model 1) (singleClone (model 1)) = 0 ∧
    (singleClone (model 1)).1 0 = 3 / 4 ∧ (singleClone (model 1)).2 = 1 / 4 ∧
    0 < (singleClone (model 1)).1 0 ∧ 0 < (singleClone (model 1)).2 := by
  have h := competitive_exclusion 0 (model (1)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1)) (affinity_order (1))
  have hp := h.2.2.2.2.2.2.2.2.1.mpr (by norm_num [breakEven, model])
  exact ⟨h.2.2.2.2.1, by norm_num [singleClone, breakEven, model],
    by norm_num [singleClone, breakEven, model], hp⟩

example : field (model (1 / 8)) (singleClone (model (1 / 8))) = 0 ∧
    (singleClone (model (1 / 8))).1 0 = -(1 / 8) ∧
    ¬ (0 < (singleClone (model (1 / 8))).1 0 ∧ 0 < (singleClone (model (1 / 8))).2) := by
  have h := competitive_exclusion 0 (model (1 / 8)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1 / 8)) (affinity_order (1 / 8))
  refine ⟨h.2.2.2.2.1, by norm_num [singleClone, breakEven, model], ?_⟩
  rw [h.2.2.2.2.2.2.2.2.1]
  norm_num [breakEven, model]

example : field (model (1 / 4)) (singleClone (model (1 / 4))) = 0 ∧
    (singleClone (model (1 / 4))).1 0 = 0 ∧
    ¬ (0 < (singleClone (model (1 / 4))).1 0 ∧ 0 < (singleClone (model (1 / 4))).2) := by
  have h := competitive_exclusion 0 (model (1 / 4)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1 / 4)) (affinity_order (1 / 4))
  refine ⟨h.2.2.2.2.1, by norm_num [singleClone, breakEven, model], ?_⟩
  rw [h.2.2.2.2.2.2.2.2.1]
  norm_num [breakEven, model]

example (e : State 2) (he : field (model 1) e = 0) (h0 : 0 < e.1 0)
    (h1 : e.1 1 = 0) (hA : 0 < e.2) : e = singleClone (model 1) ∧ e.1 0 = 3 / 4 := by
  have h := competitive_exclusion 0 (model (1)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1)) (affinity_order (1))
  have hu := h.2.2.2.2.2.2.2.2.2 e he h0 (by
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact h1) hA
  refine ⟨hu.1, ?_⟩
  have hb := hu.2.2
  norm_num [breakEven, model] at hb
  exact hb

example (z : ℝ → State 2) (hz : IsSolution (model 1) z)
    (h0 : 0 < (z 0).1 0) (h1 : 0 < (z 0).1 1) (hA : 0 < (z 0).2) :
    Bornology.IsBounded (z '' Set.Ici 0) ∧
    0 < Filter.liminf (fun t => (z t).2) atTop ∧
    Tendsto (fun t => (z t).1 1) atTop (𝓝 0) := by
  have h := competitive_exclusion 0 (model (1)) (by norm_num [model])
    (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
    (by intro i; norm_num [model]) (affinity_pos (1)) (affinity_order (1))
  have ht := h.2.2.2.1 z hz (by
    intro i
    fin_cases i
    · exact h0
    · exact h1) hA
  exact ⟨ht.1, ht.2.1, ht.2.2 1 (by decide)⟩

end DomainsTest.Biology.GerminalCenterAffinityExclusion
