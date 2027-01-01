/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.InsertBond
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrating a cluster statistic after inserting a Bernoulli bond -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech
open scoped NNReal ENNReal

/-- **Insertion identity for observables.** For a measurable real statistic of countably many
independent Bernoulli bonds, integration restricted to one bond being open equals $p$ times
its expectation with that bond forced open.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem integral_insert_open {E : Type*} [Countable E] [DecidableEq E] (e : E)
    (p : ℝ≥0) (hp : p ≤ 1) (f : ConfigSpace E → ℝ) (hf : Measurable f) :
    let μ := bernoulliProductMeasure (E := E) p hp
    ∫ ω in {ω | ω e = true}, f ω ∂μ = (p : ℝ) * ∫ ω, f (setOpen e ω) ∂μ := by
  let μ := bernoulliProductMeasure (E := E) p hp
  let O := {ω : ConfigSpace E | ω e = true}
  have hp₀ : (0 : ℝ) ≤ (p : ℝ) := p.2
  have hm : Measurable (setOpen e : ConfigSpace E → ConfigSpace E) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i = e
    · subst i; simp only [setOpen_self]; exact measurable_const
    · simpa only [setOpen_of_ne h] using
        (measurable_pi_apply i : Measurable (fun ω : E → Bool => ω i))
  have heq : μ.restrict O = (p : ℝ≥0∞) • μ.map (setOpen e) := by
    apply Measure.ext
    intro B hB
    rw [Measure.restrict_apply hB, smul_apply, smul_eq_mul, Measure.map_apply hm hB,
      Set.inter_comm]
    have h := bernoulli_insert_identity p hp e hB
    have hreal := congrArg ENNReal.ofReal h.symm
    change ENNReal.ofReal ((μ (O ∩ B)).toReal) =
      ENNReal.ofReal ((p : ℝ) * (μ ((setOpen e) ⁻¹' B)).toReal) at hreal
    rw [ENNReal.ofReal_mul hp₀, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top μ _)] at hreal
    rw [ENNReal.ofReal_coe_nnreal] at hreal
    exact hreal
  change (∫ ω, f ω ∂μ.restrict O) = _
  rw [heq, integral_smul_measure, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rfl

end MathlibExt.Probability.PercolationLocality
