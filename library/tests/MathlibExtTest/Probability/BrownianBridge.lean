/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianBridge
import MathlibExt.Probability.OrnsteinUhlenbeck
import MathlibExt.Probability.BrownianMotionExistence

/-!
# Tests for Brownian bridges

On a non-vacuous Brownian probability space, normalize an everywhere continuous representative
at time zero and apply `ProbabilityTheory.IsBrownianReal.exists_brownianBridge` with starting
point `3` and horizon `2`. The example checks conditional-law uniqueness, weak continuity,
Gaussianity, exact endpoints, the midpoint formula, and distinct laws for endpoints `7` and `-1`.

## References

* K. Siegrist, [The Brownian Bridge](https://www.randomservices.org/random/brown/Bridge.html),
  “Definition and Constructions” and “The General Brownian Bridge”.
* M. Giles, [Module 4: Monte Carlo path simulation](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf),
  pp. 28–36.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.BrownianBridge

example :
    ∃ P : Measure (ℝ≥0 → ℝ), ∃ W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsBrownianReal W P ∧ IsProbabilityMeasure P ∧
      let I := Set.Icc (0 : ℝ≥0) 2
      ∃ X : (ℝ≥0 → ℝ) → C(I, ℝ), ∃ B : ℝ → (ℝ≥0 → ℝ) → C(I, ℝ),
        ∃ ν : ℝ → ProbabilityMeasure C(I, ℝ), ∃ κ : Kernel ℝ C(I, ℝ),
          Measurable X ∧ (∀ ω t, X ω t = 3 + W t ω) ∧ Continuous ν ∧
          IsRegularConditionalDistribution κ X (fun ω => 3 + W 2 ω) P ∧
          (∀ y, κ y = (ν y : Measure C(I, ℝ))) ∧
          (∀ κ' : Kernel ℝ C(I, ℝ), ∀ ν' : ℝ → ProbabilityMeasure C(I, ℝ),
            IsRegularConditionalDistribution κ' X (fun ω => 3 + W 2 ω) P →
            Continuous ν' → (∀ y, κ' y = (ν' y : Measure C(I, ℝ))) → ν' = ν) ∧
          (∀ y, Measurable (B y) ∧ (ν y : Measure C(I, ℝ)) = P.map (B y) ∧
            IsGaussianProcess (fun t ω => B y ω t) P ∧
            ∀ ω, B y ω ⟨0, by constructor <;> norm_num⟩ = 3 ∧
              B y ω ⟨2, by constructor <;> norm_num⟩ = y) ∧
          (∀ ω, B 7 ω ⟨1, by constructor <;> norm_num⟩ =
            5 + W 1 ω - W 2 ω / 2) ∧
          (∀ ω t, B 7 ω t - B (-1) ω t = 4 * ((t : ℝ≥0) : ℝ)) ∧
          ν 7 ≠ ν (-1) := by
  obtain ⟨P, hP⟩ := exists_isPreBrownianReal_eval
  let : IsProbabilityMeasure P := hP.isGaussianProcess.isProbabilityMeasure
  obtain ⟨V, hVm, hVc, -, hV⟩ :=
    hP.exists_isBrownianReal_modification fun t => measurable_pi_apply t
  let W := fun t ω => V t ω - V 0 ω
  have hWm (t : ℝ≥0) : Measurable (W t) := (hVm t).sub (hVm 0)
  have hWc (ω : ℝ≥0 → ℝ) : Continuous fun t => W t ω :=
    (hVc ω).sub continuous_const
  have hW0 (ω : ℝ≥0 → ℝ) : W 0 ω = 0 := sub_self _
  have hW : IsBrownianReal W P := by
    refine ⟨hV.toIsPreBrownianReal.congr (fun t => ?_), Filter.Eventually.of_forall hWc⟩
    filter_upwards [hV.eval_zero_ae_eq_zero] with ω hω
    simp [W, hω]
  obtain ⟨X, B, ν, κ, hX, hXe, hν, hκ, hκν, hu, hB⟩ :=
    hW.exists_brownianBridge hWm hWc hW0 3 2 (by norm_num)
  refine ⟨P, W, hW, inferInstance, X, B, ν, κ, hX, hXe, hν, hκ, hκν, hu, ?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨(hB y).1, (hB y).2.1, (hB y).2.2.1, (hB y).2.2.2.1⟩
  · intro ω
    rw [(hB 7).2.2.2.2 ω ⟨1, by constructor <;> norm_num⟩]
    norm_num
    ring
  · intro ω t
    rw [(hB 7).2.2.2.2 ω t, (hB (-1)).2.2.2.2 ω t]
    norm_num
    ring
  · let I := Set.Icc (0 : ℝ≥0) 2
    let e : C(I, ℝ) → ℝ := fun f => f ⟨2, by constructor <;> norm_num⟩
    have he : Measurable e := ContinuousMap.measurable_eval _
    have ht (y : ℝ) : (ν y : Measure C(I, ℝ)).map e = Measure.dirac y := by
      rw [(hB y).2.1, Measure.map_map he (hB y).1]
      have hc : e ∘ B y = fun _ => y := by
        funext ω
        exact ((hB y).2.2.2.1 ω).2
      rw [hc, Measure.map_const]
      simp
    intro h
    have hdirac : Measure.dirac (7 : ℝ) = Measure.dirac (-1 : ℝ) := by
      rw [← ht 7, ← ht (-1), h]
    have := congrArg (fun μ : Measure ℝ => μ {7}) hdirac
    norm_num at this

end MathlibExtTest.Probability.BrownianBridge
