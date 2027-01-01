/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FixedResistanceFinalSize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Tests for the final-size equation of an epidemic with fixed dose resistance

Without transmission (`R = 0`) the solution of the final-size equation is `Φ(w) = w`; with
`R = 2` the root equation `x = 2 f(x)` has exactly one positive solution. A Kermack–McKendrick
epidemic with no susceptibles, force of infection `I(t) = 2 e^{-t}` and resistance `m = 1` meets
every hypothesis of the double-threshold statement with `J₀^∞ = 2 > m` and `R₀ = 0`.
-/

public section

namespace DomainsTest.Biology.Epidemiology.FixedResistanceFinalSize

open Domains.Biology.Epidemiology.FixedResistanceFinalSize
open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted
open Set Filter Topology MeasureTheory

/-- With `R = 0` the solution is `Φ(w) = w`, which is continuous and concave on `(m, ∞)`. -/
example (m : ℝ) : ContinuousOn (fun w : ℝ => w) (Ioi m) ∧ ConcaveOn ℝ (Ioi m) (fun w : ℝ => w) :=
  let h := (finalSize_root (R := 0) (m := m) le_rfl).2.2 (fun w => w) fun w hw => ⟨hw, by simp⟩
  ⟨h.1, h.2.1⟩

/-- With `R = 2` the equation `x = 2 (1 - e^{-x})` has exactly one positive solution. -/
example : ∃! x : ℝ, 0 < x ∧ x = 2 * doseResponse x :=
  (finalSize_root (R := 2) (m := 0) (by norm_num)).2.1 (by norm_num)

/-- An epidemic with no susceptibles and force of infection `2 e^{-t}` meets every hypothesis of
the double-threshold statement for `m = 1`, with `J₀^∞ = 2 > 1` and `R₀ = 0` finite. -/
example :
    let I : ℝ → ℝ := fun t => 2 * Real.exp (-t)
    let J : ℝ → ℝ := fun t => 2 * (1 - Real.exp (-t))
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0) ∧
      (∀ t, 0 < t → HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-((fun _ : ℝ => (0 : ℝ)) t * I t)) t) ∧
      (∀ t, 0 ≤ t → 0 ≤ I t) ∧ (∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t) ∧
      (∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s) ∧
      (∀ a : ℝ, 0 ≤ a → (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      (∀ᵐ a ∂(volume.restrict (Ici (0 : ℝ))), (0 : ℝ) ≤ (fun _ : ℝ => (1 : ℝ)) a) ∧
      MonotoneOn J (Ici 0) ∧
      (∀ t, 0 ≤ t → IntervalIntegrable
        (fun a => (0 : ℝ) * doseResponse (max (J (t - a) - 1) 0) * 1 * 1) volume 0 t) ∧
      (∀ t, 0 ≤ t →
        J t = (∫ a in 0..t, (0 : ℝ) * doseResponse (max (J (t - a) - 1) 0) * 1 * 1) + J t) ∧
      ENNReal.ofReal 1 < cumulativeLimit J ∧ cumulativeLimit J < ⊤ ∧
      basicReproductionNumber 0 (fun _ => 1) (fun _ => 1) < ⊤ := by
  intro I J
  have hJle : ∀ t, J t ≤ 2 := fun t => by
    have := Real.exp_pos (-t); simp only [J]; linarith
  refine ⟨zero_lt_one, le_rfl, continuousOn_const,
    fun t _ => by simpa using hasDerivAt_const t (0 : ℝ), fun t _ => by positivity,
    fun t _ => (by fun_prop : Continuous I).intervalIntegrable _ _, fun t _ => ?_,
    fun _ _ => ⟨zero_le_one, le_rfl⟩, ae_of_all _ fun _ => zero_le_one, ?_,
    fun t _ => by simp, fun t _ => by simp, ?_, ?_, by simp [basicReproductionNumber]⟩
  · have hJd : ∀ x, HasDerivAt (fun s : ℝ => 2 * (1 - Real.exp (-s))) (2 * Real.exp (-x)) x :=
      fun x => by simpa using ((hasDerivAt_neg x).exp.const_sub 1).const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hJd x)
      ((by fun_prop : Continuous I).intervalIntegrable _ _)]
    simp [J]
  · intro s _ t _ hst
    simp only [J]
    have := Real.exp_le_exp.2 (neg_le_neg hst)
    linarith
  · have hval : J (Real.log 4) = 3 / 2 := by
      simp only [J]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    set t₀ : NNReal := ⟨Real.log 4, Real.log_nonneg (by norm_num)⟩ with ht₀
    have hcoe : (t₀ : ℝ) = Real.log 4 := rfl
    calc ENNReal.ofReal 1 < ENNReal.ofReal (J t₀) := by
          rw [hcoe, hval]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
      _ ≤ cumulativeLimit J := le_iSup (fun t : NNReal => ENNReal.ofReal (J t)) t₀
  · refine lt_of_le_of_lt (iSup_le fun t => ENNReal.ofReal_le_ofReal (hJle t)) ?_
    exact ENNReal.ofReal_lt_top

end DomainsTest.Biology.Epidemiology.FixedResistanceFinalSize
