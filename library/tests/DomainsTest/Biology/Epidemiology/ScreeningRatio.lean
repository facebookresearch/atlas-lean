/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ScreeningRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-!
# Boundary days and population averaging in the screening identity
-/

open Cutoffs MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private noncomputable def pulse (v f : ℝ≥0) (s : WithTop ℤ) : Daily :=
  ⟨0, fun t => if t = 0 then v else 0, fun t => if t = 0 then f else 0, s,
    fun t ht => by simp [ht.ne]⟩

private theorem symptom_pulse (v f : ℝ≥0) (s : WithTop ℤ) : (pulse v f s).symptom = s := rfl

private theorem amount_pulse (v f : ℝ≥0) (s : WithTop ℤ) (u : WithTop ℝ) :
    amount (pulse v f s) u = if 0 < u then (f : ℝ≥0∞) else 0 := by
  rw [amount, tsum_eq_single 0]
  · simp [pulse]
  · intro t ht
    simp [pulse, ht]

private theorem no_test (f : ℝ≥0) (s : WithTop ℤ) : first (pulse 1 f s) (0 : Fin 1) 1 = ⊤ := by
  apply (first_spec _ _ _).1.mpr
  ext t
  by_cases h : t = 0 <;> simp [eligible, pulse, h]

private theorem at_zero (f : ℝ≥0) (s : WithTop ℤ) : first (pulse 2 f s) (0 : Fin 1) 1 = 0 := by
  apply ((first_spec _ _ _).2 0).mpr
  refine ⟨⟨by norm_num [pulse], Int.ModEq.refl 0⟩, ?_⟩
  intro t ht
  by_contra! hn
  simpa [pulse, hn.ne] using ht.1

/-- Equality with the detection limit is negative. A positive test with immediate
turnaround excludes that day's contribution, as does symptom isolation on that day. -/
example (f : ℝ≥0) :
    amount (pulse 1 f ⊤) (cutoff (pulse 1 f ⊤) (0 : Fin 1) 1 0) = f ∧
    amount (pulse 2 f ⊤) (cutoff (pulse 2 f ⊤) (0 : Fin 1) 1 0) = 0 ∧
    amount (pulse 2 f 0) (cutoff (pulse 2 f 0) (0 : Fin 1) 1 1) = 0 := by
  simp [amount_pulse, symptom_pulse, cutoff, no_test, at_zero, time]

private noncomputable def people (i : Fin 3) : Daily :=
  pulse (if i = 2 then 2 else 1) (if i = 2 then 3 else i.val) ⊤

/-- The three equally likely histories have symptom-only amounts `0,1,3` and screened
amounts `0,1,0`. The ratio is `1/4`, not the `1/2` obtained by averaging the two
defined individual ratios. The zero baseline needs no separate convention. -/
example : let μ := uniformOn (univ : Set (Fin 3))
    (expected μ 1 (early people (fun _ => (0 : Fin 1)) 1 0)).toReal =
      (expected μ 1 (baseline people)).toReal * (1 / 4) := by
  let μ := uniformOn (univ : Set (Fin 3))
  have avg (g : Fin 3 → ℝ≥0∞) : (∫⁻ i, g i ∂μ) = (g 0 + g 1 + g 2) / 3 := by
    simp [lintegral_fintype, Fin.sum_univ_succ, μ, uniformOn_univ, add_assoc, div_eq_mul_inv,
      add_mul]
  have hb : (∫⁻ i, baseline people i ∂μ) = 4 / 3 := by
    rw [avg]
    norm_num [baseline, people, amount_pulse, symptom_pulse, time]
  have htotal : (∫⁻ i, total (people i) ∂μ) < ⊤ := by
    have h : (fun i => total (people i)) = baseline people := by
      funext i
      simp [total, baseline, people, symptom_pulse, time, amount]
    rw [h, hb]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have he : (∫⁻ i, early people (fun _ => (0 : Fin 1)) 1 0 i ∂μ) = 1 / 3 := by
    rw [avg]
    norm_num [early, people, cutoff, no_test, at_zero, amount_pulse, symptom_pulse, time]
  have hu (i : Fin 1) : μ {ω | (0 : Fin 1) = i} = ((1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp [Subsingleton.elim i 0]
  have h := ratio μ people (fun _ => (0 : Fin 1)) (by decide) (measurable_of_finite _)
    measurable_const hu (indepFun_const_right _ _) 1 0 1 one_pos htotal
    (by rw [hb]; exact ENNReal.div_pos (by norm_num) (by norm_num))
  have hr := h.2.2.2.2.2
  rw [he, hb, ENNReal.toReal_div, ENNReal.toReal_div] at hr
  norm_num at hr
  exact hr
