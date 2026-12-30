/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Renewal

open ProbabilityTheory.SizeDependentBranching
open scoped NNReal ENNReal

-- A single ancestor has the founding size law irrespective of its label.
example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) (a : List ℕ) (t : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    Splitting.value (fun _ ↦ ρ) {a} t (f ∘ Finset.card) =
      Splitting.value (fun _ ↦ ρ) {[]} t (f ∘ Finset.card) :=
  Splitting.value_card h (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (by simp [IsAntichain]) (by simp [IsAntichain]) (by simp) t.coe_nonneg f

open MeasureTheory

-- Two siblings have the independent two-family transition.
example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) (t : ℝ≥0) (f : Finset (List ℕ) → ℝ≥0∞) :
    Splitting.value (fun _ ↦ ρ) ({[0]} ∪ {[1]}) t f =
      ∫⁻ ω, Splitting.value (fun _ ↦ ρ) {[1]} t
        (fun Z ↦ f (Splitting.atTime (fun _ ↦ ρ) {[0]} ω t ∪ Z)) ∂stepLaw (fun _ ↦ ρ) := by
  refine Splitting.value_union h (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (by simp) ?_ t.coe_nonneg f
  intro a ha b hb hab hp
  exact hab (hp.eq_of_length (by simp at ha hb; rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rfl))
