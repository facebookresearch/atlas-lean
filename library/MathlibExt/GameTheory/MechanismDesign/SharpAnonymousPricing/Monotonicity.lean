/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8Select
public import MathlibExt.GameTheory.MechanismDesign.VirtualObjectiveMonotone

@[expose] public section

/-! # The virtual objective is monotone in each revenue curve

JQ's Case I.1 reduction (and Lemma 2) raise a buyer's revenue curve pointwise and conclude that
the revenue of OPT cannot go down (optimal revenue is monotone under first-order stochastic
dominance). This file proves the corresponding statement for the virtual objective `Ψ` directly,
without Fact 1:

* `virtualObjective_mono`: adds the constant `r₀` to `sum_add_integral_virtualLaw_le_update`
  from `VirtualObjectiveMonotone` for `virtualObjective`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/- Adds the constant `r₀` to `sum_add_integral_virtualLaw_le_update` from
`VirtualObjectiveMonotone` for `virtualObjective`. -/
theorem virtualObjective_mono {n : ℕ} {r : Fin n → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (k : Fin n) {s : ℝ → ℝ}
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r k q ≤ s q) (r₀ : ℝ) :
    virtualObjective r₀ r ≤ virtualObjective r₀ (Function.update r k s) := by
  have h := sum_add_integral_virtualLaw_le_update hr hc k hs hsc hle
  unfold virtualObjective vTail
  linarith

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
