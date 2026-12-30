/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SelfReplicatorOptimalAllocation

open Biology.SelfReplicator MeasureTheory Set WantedExt.Biology.SelfReplicatorWanted

-- The upper bound applies as soon as both components of the vector field vanish.
example (E_M K α p r : ℝ) (hE : 0 < E_M) (hK : 0 < K) (hα : α ∈ Ioo 0 1)
    (hp : 0 < p) (hr : r ∈ Ioo 0 1) (hμ : 0 < p / (K + p) * r)
    (hdp : (1 - r) * E_M - (1 + p) * (p / (K + p)) * r = 0)
    (hdr : p / (K + p) * r * (α - r) = 0) :
    p / (K + p) * r ≤ E_M / (E_M + 2 * Real.sqrt (K * E_M) + 1) := by
  apply (growth_optimal_constant_allocation E_M K hE hK).1 α p r hα hp hr _ hμ
  let model := selfReplicatorModel E_M K hE hK (fun _ => α) aemeasurable_const
    (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p r hp hr
  apply (model.2 _ _ _).2
  refine ⟨fun _ _ => ⟨hp, hr⟩, fun _ _ => ?_, rfl, rfl, ?_, fun _ _ => rfl⟩
  · simp [AbsolutelyContinuousOnInterval, tendsto_const_nhds]
  · exact Filter.Eventually.of_forall fun _ => by
      simpa only [hdp, hdr] using
        And.intro (hasDerivWithinAt_const _ _ p) (hasDerivWithinAt_const _ _ r)

-- The attaining solution gives a zero of both components at the stated allocation.
example (E_M K : ℝ) (hE : 0 < E_M) (hK : 0 < K) :
    let s := Real.sqrt (K * E_M)
    let α := (E_M + s) / (E_M + 2 * s + 1)
    α ∈ Ioo 0 1 ∧ ∃ p r : ℝ, 0 < p ∧ r ∈ Ioo 0 1 ∧
      (1 - r) * E_M - (1 + p) * (p / (K + p)) * r = 0 ∧
      p / (K + p) * r * (α - r) = 0 ∧ p / (K + p) * r = E_M / (E_M + 2 * s + 1) := by
  intro s α
  obtain ⟨hα, p, r, hp, hr, h, hμ⟩ := (growth_optimal_constant_allocation E_M K hE hK).2
  let model := selfReplicatorModel E_M K hE hK (fun _ => α) aemeasurable_const
    (fun _ _ => ⟨hα.1.le, hα.2.le⟩) p r hp hr
  have hODE := ((model.2 _ _ _).1 h).2.2.2.2.1
  have : (ae (volume.restrict (Ici (0 : ℝ)))).NeBot := ae_restrict_neBot.mpr (by simp)
  obtain ⟨t, ht, hdp, hdr⟩ := ((ae_restrict_mem measurableSet_Ici).and hODE).exists
  have hu := uniqueDiffOn_Ici 0 t ht
  exact ⟨hα, p, r, hp, hr, hu.eq_deriv _ hdp (hasDerivWithinAt_const _ _ p),
    hu.eq_deriv _ hdr (hasDerivWithinAt_const _ _ r), hμ⟩
