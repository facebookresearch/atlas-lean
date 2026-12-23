/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.TwoProcessCircleMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for the down and up maps of the two-process model

1. The down map's value at `t₀` is a hit of the lower threshold by the sleep pressure after `t₀`.
2. The up map's value at `t₀` is a hit of the upper threshold by the wake pressure after `t₀`.
3. The next sleep onset `sleepMap` gives is later than the starting time.
4. With amplitude zero the down map is explicit: `t₀ + χs * log (H₀plus / H₀minus)`.
5. With amplitude zero the up map is explicit: `t₀ + χw * log ((1 - H₀minus) / (1 - H₀plus))`.
-/

open WantedExt.Biology.TwoProcessCircleMapWanted

namespace DomainsTest.Biology.Physiology.TwoProcessCircleMap

variable {χs χw a H₀minus H₀plus : ℝ} (hχs : 0 < χs) (hχw : 0 < χw) (ha : 0 ≤ a)
  (hminus : a < H₀minus) (hgap : H₀minus < H₀plus) (hplus : H₀plus < 1 - a)

include hχs hχw ha hminus hgap hplus

-- 1. The down map gives a hit after the starting time.
example (t₀ : ℝ) :
    let Td := (two_process_circle_map χs χw a H₀minus H₀plus hχs hχw ha hminus hgap hplus).1.1
    t₀ < Td t₀ ∧ sleepPressure χs a H₀plus (Td t₀) t₀ = threshold H₀minus a (Td t₀) :=
  ((two_process_circle_map χs χw a H₀minus H₀plus hχs hχw ha hminus hgap hplus).2.1 t₀).1

-- 2. The up map gives a hit after the starting time.
example (t₀ : ℝ) :
    let Tu := (two_process_circle_map χs χw a H₀minus H₀plus hχs hχw ha hminus hgap hplus).1.2
    t₀ < Tu t₀ ∧ wakePressure χw a H₀minus (Tu t₀) t₀ = threshold H₀plus a (Tu t₀) :=
  ((two_process_circle_map χs χw a H₀minus H₀plus hχs hχw ha hminus hgap hplus).2.2 t₀).1

-- 3. The next sleep onset, after one down and one up step, is later than the starting time.
example (t₀ : ℝ) :
    let M := two_process_circle_map χs χw a H₀minus H₀plus hχs hχw ha hminus hgap hplus
    t₀ < sleepMap M.1.1 M.1.2 t₀ := by
  intro M
  have h1 := ((M.2.1 t₀).1).1
  have h2 := ((M.2.2 (M.1.1 t₀)).1).1
  exact h1.trans h2

omit hχs hχw ha hminus hgap hplus

-- 4. With amplitude zero the down map is explicit.
example (hχs : 0 < χs) (hχw : 0 < χw) (hminus : 0 < H₀minus) (hgap : H₀minus < H₀plus)
    (hplus : H₀plus < 1 - 0) (t₀ : ℝ) :
    (two_process_circle_map χs χw 0 H₀minus H₀plus hχs hχw le_rfl hminus hgap hplus).1.1 t₀ =
      t₀ + χs * Real.log (H₀plus / H₀minus) := by
  have hP : 0 < H₀plus := hminus.trans hgap
  have hlog : Real.log (H₀minus / H₀plus) = -Real.log (H₀plus / H₀minus) := by
    rw [Real.log_div hminus.ne' hP.ne', Real.log_div hP.ne' hminus.ne']
    ring
  refine (((two_process_circle_map χs χw 0 H₀minus H₀plus hχs hχw le_rfl hminus hgap
    hplus).2.1 t₀).unique ⟨⟨?_, ?_⟩, ?_⟩)
  · have : 0 < Real.log (H₀plus / H₀minus) := Real.log_pos ((one_lt_div hminus).2 hgap)
    nlinarith
  · simp only [sleepPressure, threshold, zero_mul, add_zero]
    rw [show (t₀ - (t₀ + χs * Real.log (H₀plus / H₀minus))) / χs =
        -Real.log (H₀plus / H₀minus) by rw [div_eq_iff hχs.ne']; ring,
      Real.exp_neg, Real.exp_log (div_pos hP hminus)]
    field_simp
  · rintro t ⟨-, heq⟩
    simp only [sleepPressure, threshold, zero_mul, add_zero] at heq
    have hexp : Real.exp ((t₀ - t) / χs) = H₀minus / H₀plus := by
      rw [eq_div_iff hP.ne', mul_comm]
      exact heq
    have ht : (t₀ - t) / χs = -Real.log (H₀plus / H₀minus) := by
      rw [← hlog, ← hexp, Real.log_exp]
    rw [div_eq_iff hχs.ne'] at ht
    linarith [mul_comm χs (Real.log (H₀plus / H₀minus))]

-- 5. With amplitude zero the up map is explicit.
example (hχs : 0 < χs) (hχw : 0 < χw) (hminus : 0 < H₀minus) (hgap : H₀minus < H₀plus)
    (hplus : H₀plus < 1 - 0) (t₀ : ℝ) :
    (two_process_circle_map χs χw 0 H₀minus H₀plus hχs hχw le_rfl hminus hgap hplus).1.2 t₀ =
      t₀ + χw * Real.log ((1 - H₀minus) / (1 - H₀plus)) := by
  have hB : 0 < 1 - H₀plus := by linarith
  have hA : 0 < 1 - H₀minus := by linarith
  have hlog : Real.log ((1 - H₀plus) / (1 - H₀minus)) =
      -Real.log ((1 - H₀minus) / (1 - H₀plus)) := by
    rw [Real.log_div hB.ne' hA.ne', Real.log_div hA.ne' hB.ne']
    ring
  refine (((two_process_circle_map χs χw 0 H₀minus H₀plus hχs hχw le_rfl hminus hgap
    hplus).2.2 t₀).unique ⟨⟨?_, ?_⟩, ?_⟩)
  · have : 0 < Real.log ((1 - H₀minus) / (1 - H₀plus)) :=
      Real.log_pos ((one_lt_div hB).2 (by linarith))
    nlinarith
  · simp only [wakePressure, threshold, zero_mul, add_zero]
    rw [show (t₀ - (t₀ + χw * Real.log ((1 - H₀minus) / (1 - H₀plus)))) / χw =
        -Real.log ((1 - H₀minus) / (1 - H₀plus)) by rw [div_eq_iff hχw.ne']; ring,
      Real.exp_neg, Real.exp_log (div_pos hA hB)]
    field_simp
    ring
  · rintro t ⟨-, heq⟩
    simp only [wakePressure, threshold, zero_mul, add_zero] at heq
    have hexp : Real.exp ((t₀ - t) / χw) = (1 - H₀plus) / (1 - H₀minus) := by
      rw [eq_div_iff hA.ne']
      linarith
    have ht : (t₀ - t) / χw = -Real.log ((1 - H₀minus) / (1 - H₀plus)) := by
      rw [← hlog, ← hexp, Real.log_exp]
    rw [div_eq_iff hχw.ne'] at ht
    linarith [mul_comm χw (Real.log ((1 - H₀minus) / (1 - H₀plus)))]

end DomainsTest.Biology.Physiology.TwoProcessCircleMap
