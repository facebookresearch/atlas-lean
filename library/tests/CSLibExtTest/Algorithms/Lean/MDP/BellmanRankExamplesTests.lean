/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BellmanRankExamples
import MathlibExt.Probability.FiniteProbability

/-!
# Tests for the Bellman rank of tabular and low-rank processes

The examples hold in every model of a contextual decision process with horizon $H$ on finitely
many contexts, whose singletons are measurable, for every class of value functions bounded by $C$
with any policies:

* the Bellman rank with norm parameter $(2C+1)\sqrt{|\mathcal X|}$ is at most the number of
  contexts; this example assumes finitely many contexts and the bound on the class;
* a process whose next context depends neither on the current context nor on the action has
  Bellman rank at most $1$ for the norm parameter $2C+1$; this example assumes the same, with one
  law of the next context;
* if the law of the context at each step is the same under every roll-in policy of the class, the
  Bellman rank is at most $1$ for the norm parameter $2C+1$; this example assumes the same, with
  that one law per step.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.BellmanRankExamplesTest

open Finset Cslib.Algorithms.Lean.MarkovDecision ContextualDecisionProcess

variable {X A : Type} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]
  [MeasurableSingletonClass X] [Fintype X]

/-- The Bellman rank is at most the number of contexts. The example assumes finitely many
contexts and that every value function of the class is bounded by $C$. -/
example (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C) :
    M.bellmanRank pol 𝓕 ((2 * C + 1) * Real.sqrt (Fintype.card X)) ≤ Fintype.card X :=
  bellmanRank_le_card M pol 𝓕 hC le_rfl

/-- A process whose next context depends neither on the current context nor on the action has
Bellman rank at most $1$. The example assumes finitely many contexts, one law $q$ of the next
context and that every value function of the class is bounded by $C$. -/
example (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C) (q : PMF X)
    (hq : ∀ x a, M.trans x a = q) :
    M.bellmanRank pol 𝓕 (2 * C + 1) ≤ 1 := by
  refine bellmanRank_le_of_lowRank Nat.one_pos M pol 𝓕 (B := 1) (B' := 1)
    (φ := fun _ _ _ ↦ 1) (μ := fun x' _ ↦ (q x').toReal) (fun x a x' ↦ by simp [hq x a])
    (fun x a ↦ by simp) ?_ hC le_rfl (le_of_eq (by ring))
  · calc ∑ x', Real.sqrt (∑ _i : Fin 1, (q x').toReal ^ 2) = ∑ x', (q x').toReal := by
          refine sum_congr rfl fun x' _ ↦ ?_
          rw [sum_const, card_univ, Fintype.card_fin, one_smul,
            Real.sqrt_sq ENNReal.toReal_nonneg]
      _ = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q
      _ ≤ 1 := le_rfl

/-- If the law of the context at each step is the same under every roll-in policy of the class,
the Bellman rank is at most $1$. The example assumes finitely many contexts, one law of the
context per step and that every value function of the class is bounded by $C$. -/
example (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A)
    (𝓕 : Set (X → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C) (q : ℕ → PMF X)
    (hq : ∀ h, ∀ f' ∈ 𝓕, M.contextLaw (pol f') h = q h) :
    M.bellmanRank pol 𝓕 (2 * C + 1) ≤ 1 := by
  have hcard : Fintype.card Unit = 1 := Fintype.card_unit
  have h := bellmanRank_le_card_of_mixture M pol 𝓕 (L := Unit) (fun h _ ↦ q h)
    (w := fun _ _ _ ↦ 1) (fun h _ f' hf' _ ↦ zero_le_one) (fun h _ f' hf' ↦ by simp)
    (fun h _ f' hf' x ↦ by rw [hq h f' hf']; simp) hC
    (by rw [Fintype.card_unit, Nat.cast_one, Real.sqrt_one, mul_one])
  rwa [hcard] at h

end Cslib.Algorithms.Lean.MarkovDecision.BellmanRankExamplesTest
