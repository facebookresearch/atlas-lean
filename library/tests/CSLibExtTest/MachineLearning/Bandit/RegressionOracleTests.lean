/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.RegressionOracle

/-!
# Tests for contextual bandits with online regression oracles

The examples hold for every set of contexts and every set of actions:

* a bandit whose rewards are the point masses at the values of a member of the class is
  realizable by that member; this example assumes that member in the class and its values in
  $[0, 1]$;
* a run whose reward is the value of a member of the class at the pair of the round is realizable
  by that member; this example assumes that member in the class with values in $[0, 1]$,
  measurable on the pairs, a probability law and measurable contexts and actions;
* an oracle with square-loss regret at most $R$ for a class has square-loss regret at most $R'$
  for every bound $R' \ge R$; this example assumes the first promise and the two bounds;
* the regret of a learner that plays an action of largest mean reward at every round is $0$; this
  example assumes finitely many actions, at least one, and that choice of actions.
-/

namespace Cslib.MachineLearning.Bandit.RegressionOracleTest

open Finset MeasureTheory Cslib.MachineLearning.Bandit

variable {X A : Type}

/-- A bandit whose rewards are the point masses at the values of a member of the class is
realizable by that member. The example assumes that member in the class and its values in
$[0, 1]$. -/
example (𝓕 : Set (X → A → ℝ)) {f₀ : X → A → ℝ} (hf₀ : f₀ ∈ 𝓕)
    (hIcc : ∀ x a, f₀ x a ∈ Set.Icc (0 : ℝ) 1) :
    IsRealizable 𝓕 (fun x a ↦ Measure.dirac (f₀ x a)) f₀ where
  mem_class := hf₀
  isProbabilityMeasure _ _ := by infer_instance
  ae_mem_Icc x a := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (hIcc x a)
  integral_eq x a := integral_dirac _ _

/-- A run whose reward is the value of a member of the class at the pair of the round is
realizable by that member. The example assumes that member in the class with values in $[0, 1]$,
measurable on the pairs, a probability law and measurable contexts and actions. -/
example {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    (𝓕 : Set (X → A → ℝ)) {f₀ : X → A → ℝ} (hf₀ : f₀ ∈ 𝓕)
    (hIcc : ∀ x a, f₀ x a ∈ Set.Icc (0 : ℝ) 1) (hmeas : Measurable (Function.uncurry f₀))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℕ → Ω → X) (a : ℕ → Ω → A)
    (hpair : ∀ t, Measurable fun ω ↦ (x t ω, a t ω)) :
    IsRealizableRun 𝓕 μ x a (fun t ω ↦ f₀ (x t ω) (a t ω)) f₀ := by
  refine ⟨hf₀, fun t ↦ Filter.Eventually.of_forall fun ω ↦ hIcc _ _, fun t ↦ ?_⟩
  have hle : MeasurableSpace.comap (fun ω ↦ (x t ω, a t ω)) inferInstance ≤
      ‹MeasurableSpace Ω› := by
    rintro s ⟨u, hu, rfl⟩
    exact (hpair t) hu
  have hpm : Measurable[MeasurableSpace.comap (fun ω ↦ (x t ω, a t ω)) inferInstance]
      fun ω ↦ (x t ω, a t ω) := Measurable.of_comap_le le_rfl
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (x t ω, a t ω)) inferInstance]
      fun ω ↦ f₀ (x t ω) (a t ω) := (hmeas.comp hpm).stronglyMeasurable
  have hint : Integrable (fun ω ↦ f₀ (x t ω) (a t ω)) μ := by
    refine Integrable.of_mem_Icc 0 1 ((hmeas.comp (hpair t)).aemeasurable)
      (Filter.Eventually.of_forall fun ω ↦ hIcc _ _)
  rw [condExp_of_stronglyMeasurable hle hsm hint]

/-- An oracle with square-loss regret at most $R$ has square-loss regret at most every larger
bound. The example assumes the first promise and the two bounds. -/
example (oracle : RegressionOracle X A) (𝓕 : Set (X → A → ℝ)) {R R' : ℕ → ℝ}
    (hR : HasSquareLossRegret oracle 𝓕 R) (hle : ∀ T, R T ≤ R' T) :
    HasSquareLossRegret oracle 𝓕 R' := fun T x a r hr ↦ (hR T x a r hr).trans (hle T)

/-- The regret of a learner that plays an action of largest mean reward at every round is $0$.
The example assumes finitely many actions, at least one, and that choice of actions. -/
example [Finite A] [Nonempty A] (fstar : X → A → ℝ) (x : ℕ → X) (a : ℕ → A)
    (ha : ∀ t, ∀ b, fstar (x t) b ≤ fstar (x t) (a t)) (T : ℕ) :
    contextualRegret fstar x a T = 0 := by
  have := Fintype.ofFinite A
  refine sum_eq_zero fun t _ ↦ ?_
  have hsup : (⨆ b, fstar (x t) b) = fstar (x t) (a t) :=
    le_antisymm (ciSup_le (ha t)) (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (a t))
  rw [hsup, sub_self]

end Cslib.MachineLearning.Bandit.RegressionOracleTest
