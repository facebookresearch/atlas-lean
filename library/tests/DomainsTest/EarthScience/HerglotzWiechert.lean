/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.HerglotzWiechert
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Seismic inversion for unit speed

The modified slowness is the identity. The turning radius is the parameter itself,
so the Abel integral recovers the logarithm of a known radius ratio. At the surface
parameter, outside the theorem's open interval, both ray integrals vanish.
-/

open Set WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted

example {a b p : ℝ} (ha : 0 < a) (hp : p ∈ Ioo a b) :
    turningRadius id a b p = p ∧ Real.log (b / p) =
      (1 / Real.pi) * ∫ q in p..b, epicentralDistance id a b q / Real.sqrt (q ^ 2 - p ^ 2) := by
  have hab := hp.1.trans hp.2
  have h := herglotz_wiechert_seismic_abel_inversion b a (fun _ => 1) ha hab
    (fun _ _ => zero_lt_one) (by simp only [div_one]; exact contDiffOn_id)
    (fun r hr => by simp [derivWithin_id' r (Icc a b) (uniqueDiffOn_Icc hab r hr)])
  simp only [div_one] at h
  have ht := (h.1 p hp).2
  have hi := (h.2.2.1 p hp).1
  rw [ht] at hi
  exact ⟨ht, hi⟩

example {a b : ℝ} (hab : a ≤ b) :
    epicentralDistance id a b b = 0 ∧ travelTime id a b b = 0 := by
  have ht : turningRadius id a b b = b := by
    apply IsLeast.csInf_eq
    exact ⟨⟨right_mem_Icc.mpr hab, fun s h => (h.1.not_ge h.2).elim⟩,
      fun r hr => le_of_not_gt fun h => lt_irrefl b (hr.2 b ⟨h, le_rfl⟩)⟩
  simp [epicentralDistance, travelTime, ht]
