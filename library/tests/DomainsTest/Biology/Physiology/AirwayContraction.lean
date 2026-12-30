/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.AirwayContraction

/-! # Baseline and final airway measurements -/

open WantedExt.Biology.HexagonalSpringNetworkWanted Mesh

example (i : Fin 6) : dist (loop 0 i) 0 = Metric.diam (polygonTrace (loop 0)) / 2 := by
  rw [radial, diameter]
  norm_num

example : area (airway (1 / 100)) < area (airway 0) := by
  obtain ⟨_, _, he, hs⟩ := area_loss (by norm_num : (0 : ℝ) < 1 / 100) le_rfl
  exact he.trans_lt hs
