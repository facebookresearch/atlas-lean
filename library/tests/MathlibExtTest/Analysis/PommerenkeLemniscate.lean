/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PommerenkeLemniscate

/-! # Tests for Pommerenke's theorem on connected lemniscates -/

namespace MathlibExtTest.Analysis.PommerenkeLemniscate

open MathlibExt.Analysis.ConnectedLemniscateRadiusTwoErdosProblem1046Wanted
open MathlibExt.Analysis.PommerenkeLemniscate Polynomial

/-- Erdős Problem 1046, with its definitions unfolded. -/
example : ∀ f : ℂ[X], f.Monic → IsConnected {z : ℂ | ‖f.eval z‖ < 1} →
    ∃ c : ℂ, {z : ℂ | ‖f.eval z‖ < 1} ⊆ Metric.ball c 2 :=
  connectedLemniscateInDiscRadiusTwo_holds

/-- The disc is centred at the mean of the zeros, counted with multiplicity. -/
example (f : ℂ[X]) (hf : f.Monic) (hE : IsConnected (lemniscate f)) :
    lemniscate f ⊆ Metric.ball (f.roots.sum / f.natDegree) 2 :=
  pommerenke_centroid_bound f hf hE

/-- The hypotheses hold for `X - a`, whose lemniscate is the unit disc centred at `a`. -/
example (a : ℂ) : IsConnected (lemniscate (X - C a)) := by
  have h : lemniscate (X - C a) = Metric.ball a 1 := by
    ext z
    simp [lemniscate, dist_eq_norm]
  rw [h]
  exact Metric.isConnected_ball one_pos

end MathlibExtTest.Analysis.PommerenkeLemniscate
