/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExtendedLLRChangeOfMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for the change of measure for the extended log-likelihood ratio

The examples apply `InformationTheory.extendedLLR_change_of_measure`:
* with $P = \frac12 \delta_a + \frac12 \delta_c$, $Q = \delta_a$ and $\mu = \delta_a + \delta_c$,
  where $T$ takes the finite value $-1$ at $a$ and $+\infty$ at $c$;
* with $\mu = \delta_a + \delta_c$ for two points $a \ne c$, $p = 1_{\{a\}}$ and $q = 1_{\{c\}}$,
  so that $P = \delta_a$ and $Q = \delta_c$ are mutually singular; then $T(a) = +\infty$ and
  $T(c) = -\infty$, and both sides of each identity vanish.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExtTest.InformationTheory.ExtendedLLRChangeOfMeasure

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- For $P = \frac12 \delta_a + \frac12 \delta_c$ and $Q = \delta_a$ with $a \ne c$, densities
$p = \frac12$ and $q = 1_{\{a\}}$ against $\mu = \delta_a + \delta_c$ give $T(a) = \log_2 \frac12 = -1$
and $T(c) = +\infty$, and the first identity evaluates the weighted integral
$\int h \, 2^{-T} \, dP$ to $h(a)$. -/
example (a c : X) (hac : a ≠ c) (h : X → ℝ≥0∞) (hh : Measurable h) :
    let P : Measure X := (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac c
    let p : X → ℝ≥0 := fun _ => 2⁻¹
    let q : X → ℝ≥0 := Set.indicator {a} 1
    let T : X → EReal := fun x =>
      if 0 < p x then
        if 0 < q x then ((Real.logb 2 ((p x : ℝ) / (q x : ℝ)) : ℝ) : EReal) else ⊤
      else if 0 < q x then ⊥ else 0
    ∫⁻ x, h x * EReal.exp (-T x * (Real.log 2 : EReal)) ∂P = h a := by
  intro P p q T
  have hca : c ≠ a := hac.symm
  have : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hp : Measurable p := measurable_const
  have hq : Measurable q := measurable_const.indicator (measurableSet_singleton a)
  have hPp : ∀ s, MeasurableSet s →
      P s = ∫⁻ x in s, (p x : ℝ≥0∞) ∂(Measure.dirac a + Measure.dirac c) := by
    intro s hs
    classical
    rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac, setLIntegral_dirac]
    by_cases has : a ∈ s <;> by_cases hcs : c ∈ s <;>
      simp [P, p, has, hcs, Measure.dirac_apply]
  have hQq : ∀ s, MeasurableSet s →
      Measure.dirac a s = ∫⁻ x in s, (q x : ℝ≥0∞) ∂(Measure.dirac a + Measure.dirac c) := by
    intro s hs
    classical
    rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac, setLIntegral_dirac]
    by_cases has : a ∈ s <;> by_cases hcs : c ∈ s <;>
      simp [q, has, hcs, hca, Measure.dirac_apply]
  rw [← (InformationTheory.extendedLLR_change_of_measure P (Measure.dirac a)
    (Measure.dirac a + Measure.dirac c) p q hp hq hPp hQq 2 one_lt_two h hh).1, lintegral_dirac]
  rw [Set.indicator_of_mem]
  show ⊥ < T a
  simp only [T, p, q, Set.indicator_of_mem (Set.mem_singleton a)]
  simpa using EReal.bot_lt_coe (-1)

/-- For mutually singular Dirac masses $P = \delta_a$ and $Q = \delta_c$, the identities read
$0 = 0$: under $Q$ the ratio is $-\infty$, and under $P$ the weight $\exp_b(-T) = \exp_b(-\infty)$
vanishes. -/
example (a c : X) (hac : a ≠ c) (h : X → ℝ≥0∞) (hh : Measurable h) :
    let p : X → ℝ≥0 := Set.indicator {a} 1
    let q : X → ℝ≥0 := Set.indicator {c} 1
    let T : X → EReal := fun x =>
      if 0 < p x then
        if 0 < q x then ((Real.logb 2 ((p x : ℝ) / (q x : ℝ)) : ℝ) : EReal) else ⊤
      else if 0 < q x then ⊥ else 0
    ∫⁻ x, {x | ⊥ < T x}.indicator h x ∂(Measure.dirac c) = 0 ∧
      ∫⁻ x, {x | T x < ⊤}.indicator h x ∂(Measure.dirac a) = 0 := by
  intro p q T
  let μ := Measure.dirac a + Measure.dirac c
  have hca : c ≠ a := hac.symm
  have hp : Measurable p := measurable_const.indicator (measurableSet_singleton a)
  have hq : Measurable q := measurable_const.indicator (measurableSet_singleton c)
  have hPp : ∀ s, MeasurableSet s →
      Measure.dirac a s = ∫⁻ x in s, (p x : ℝ≥0∞) ∂μ := by
    intro s hs
    classical
    rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac, setLIntegral_dirac]
    by_cases has : a ∈ s <;> by_cases hcs : c ∈ s <;>
      simp [p, has, hcs, hca, Measure.dirac_apply]
  have hQq : ∀ s, MeasurableSet s →
      Measure.dirac c s = ∫⁻ x in s, (q x : ℝ≥0∞) ∂μ := by
    intro s hs
    classical
    rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac, setLIntegral_dirac]
    by_cases has : a ∈ s <;> by_cases hcs : c ∈ s <;>
      simp [q, has, hcs, hac, Measure.dirac_apply]
  have := InformationTheory.extendedLLR_change_of_measure (Measure.dirac a) (Measure.dirac c) μ
    p q hp hq hPp hQq 2 one_lt_two h hh
  have hlog : (0 : EReal) < (Real.log 2 : EReal) := by
    exact_mod_cast Real.log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · rw [this.1, lintegral_dirac]
    simp [p, q, hac, EReal.bot_mul_of_pos hlog]
  · rw [this.2, lintegral_dirac]
    simp [p, q, hca, EReal.bot_mul_of_pos hlog]

end MathlibExtTest.InformationTheory.ExtendedLLRChangeOfMeasure
