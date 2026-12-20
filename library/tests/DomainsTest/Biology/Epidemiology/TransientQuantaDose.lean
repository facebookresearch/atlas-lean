/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.TransientQuantaDose

/-!
# Tests for the transient quanta concentration and dose

A clean unit-volume room with one infectious occupant emitting at unit rate and unit removal rate:
the concentration rises to its steady state, the dose inhaled over one hour at unit inhalation
rate is $e^{-1}$, and the infection probability is $1 - e^{-e^{-1}}$.
-/

open Set MeasureTheory ProbabilityTheory Domains.Biology.Epidemiology.TransientQuantaDose

-- A room of unit volume that starts clean, with one emitter at unit rate and unit removal rate:
-- the concentration `1 - e^{-t}` solves the mass balance.
private theorem hasDerivAt_clean (t : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.exp (-t))
      (1 * ((1 : ℕ) : ℝ) / 1 - (1 + 0 + 0) * (1 - Real.exp (-t))) t := by
  convert ((hasDerivAt_neg t).exp).const_sub 1 using 1
  push_cast
  ring

-- The concentration rises toward the steady state, and the dose over one hour at unit inhalation
-- rate is `e^{-1}`, below the steady-state dose `1`.
example : MonotoneOn (fun t : ℝ ↦ 1 - Real.exp (-t)) (Ici 0) ∧
    ∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) = Real.exp (-1) := by
  have h := transient_quanta_concentration_and_dose (V := 1) (I := 1) (ERq := 1) (AER := 1)
    (k := 0) (lam := 0) (n₀ := 0) (IR := 1) (T := 1) one_pos zero_le_one
    (by norm_num) le_rfl zero_le_one zero_le_one (fun t _ ↦ hasDerivAt_clean t) (by simp)
  dsimp only at h
  refine ⟨h.2.1 (by norm_num), ?_⟩
  have hD := h.2.2.2.2.1
  norm_num at hD
  linarith

-- The infection probability for that exposure is `1 - exp (-e^{-1})`.
example : (poissonMeasure (Real.exp (-1)).toNNReal).real {m | 1 ≤ m} =
    1 - Real.exp (-Real.exp (-1)) := by
  have h := transient_quanta_concentration_and_dose (V := 1) (I := 1) (ERq := 1) (AER := 1)
    (k := 0) (lam := 0) (n₀ := 0) (IR := 1) (T := 1) one_pos zero_le_one
    (by norm_num) le_rfl zero_le_one zero_le_one (fun t _ ↦ hasDerivAt_clean t) (by simp)
  dsimp only at h
  have hD : (1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) = Real.exp (-1) := by
    rw [h.2.2.2.2.1]
    norm_num
  have hP := h.2.2.2.2.2.2
  rwa [hD] at hP
