/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ERealUpperDarbouxIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for the upper Darboux integral of extended-real data

Constant data `c` on `[a, b]` give `c (b - a)`, and data identically `-∞` give `-∞`.
-/

open MeasureTheory Set MathlibExt.Analysis.Integration

/-- A constant function is a step function on `[a, b]` for `a < b`: take the partition `a < b`. -/
private lemma isStepOn_const {a b : ℝ} (hab : a < b) (c : ℝ) : IsStepOn (fun _ => c) a b :=
  ⟨⟨1, ![a, b], Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa using hab, rfl, rfl⟩,
    fun _ => ⟨c, fun _ _ => rfl⟩⟩

-- Constant data `c` on `[a, b]` give `c (b - a)`.
example {a b : ℝ} (hab : a < b) (c : ℝ) :
    erealUpperDarbouxIntegral (fun _ => (c : EReal)) a b = ((c * (b - a) : ℝ) : EReal) := by
  have hint : ∫ t in a..b, (fun _ => c) t = c * (b - a) := by simp [mul_comm]
  apply le_antisymm
  · have h := erealUpperDarbouxIntegral_le (v := fun _ => (c : EReal)) (isStepOn_const hab c)
      fun _ _ => le_rfl
    rwa [hint] at h
  · refine le_iInf fun s => le_iInf fun hs => le_iInf fun hv => ?_
    rw [EReal.coe_le_coe_iff, ← hint]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (IsStepOn.intervalIntegrable hs) fun t ht => EReal.coe_le_coe_iff.1 (hv t ht)

-- Data identically `-∞` give `-∞`: constant majorants make the integral as negative as we like.
example {a b : ℝ} (hab : a < b) : erealUpperDarbouxIntegral (fun _ => ⊥) a b = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hba : 0 < b - a := sub_pos.2 hab
  have h := erealUpperDarbouxIntegral_le (v := fun _ => ⊥) (isStepOn_const hab ((y - 1) / (b - a)))
    fun _ _ => bot_le
  have hint : ∫ t in a..b, (fun _ => (y - 1) / (b - a)) t = y - 1 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  rw [hint] at h
  exact h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
