/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.FisherStefanReceding

open Domains.Biology.FisherStefan WantedExt.Biology.FisherStefanTravellingWavesWanted
open Filter Topology Asymptotics

namespace DomainsTest.Biology.Dynamics.FisherStefanReceding

-- The strict range is attained by a wave at a concrete receding speed.
example : ∃ (κ : ℝ) (U V : ℝ → ℝ), IsFisherStefanWave (-10) κ U V ∧ -1 < κ ∧ κ < 0 := by
  obtain ⟨κ, U, V, hw⟩ := (exists_fisherStefanWave_iff (-10)).1.mpr (by norm_num)
  obtain ⟨hl, hu, -⟩ := fast_receding_fisherStefan_waves.1 _ _ _ _ (by norm_num) hw
  exact ⟨κ, U, V, hw, hl, hu⟩

-- For negative speed the positive inner coordinate 1 is on the physical side of the edge.
example (κ : ℝ) (U V : ℝ → ℝ) (hw : IsFisherStefanWave (-1) κ U V) :
    HasDerivAt (fun x => U (-x)) (-V (-1)) 1 := by
  simpa [div_neg] using
    ((fast_receding_fisherStefan_waves.1 _ _ _ _ (by norm_num) hw).2.2 1 one_pos).1

-- Any forward choice also satisfies the inverse law, without a uniqueness hypothesis.
example (κ : ℝ → ℝ) (U V : ℝ → ℝ → ℝ) (hw : ∀ c < 0, IsFisherStefanWave c (κ c) (U c) (V c)) :
    (fun c : ℝ => c) ~[atBot] (fun c => -1 / Real.sqrt (2 * (κ c + 1))) := by
  have ht := (fast_receding_fisherStefan_waves.2.1 κ U V hw).2.1
  exact fast_receding_fisherStefan_waves.2.2.1 ((eventually_lt_atBot 0).mono fun c hc =>
    ⟨hc, U c, V c, hw c hc⟩) ht

end DomainsTest.Biology.Dynamics.FisherStefanReceding
