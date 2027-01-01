/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.SatisficingSearch
import Mathlib.Tactic

/-!
# Tests for the length of a satisficing search

* The coordinates of an infinite product of copies of a law without atoms are independent offers
  with that law; with $10$ earlier offers and the second best as aspiration, the mean length is
  $10$.
* With $10$ earlier offers and the third best as aspiration, the mean length is $5$.
* With $3$ earlier offers and the second best as aspiration, the search examines more than one
  new offer with probability $1/2$.
* With $2$ earlier offers and the best as aspiration, the search examines more than $2$ new
  offers with probability $1/2$, and its mean length is infinite.

All examples but the first assume independent offers with a common law without atoms; the first
builds such offers.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.SatisficingSearch

namespace MathlibExtTest.Probability.SatisficingSearch

-- The coordinates of an infinite product: 10 earlier offers, second best, mean length 10.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∫⁻ ω, (searchLength 2 (fun j (ω : Fin 10 ⊕ ℕ → ℝ) => ω (Sum.inl j))
      (fun s ω => ω (Sum.inr s)) ω : ℝ≥0∞) ∂(Measure.infinitePi fun _ => ν) = 10 := by
  have hind : iIndepFun (Sum.elim (fun j (ω : Fin 10 ⊕ ℕ → ℝ) => ω (Sum.inl j))
      (fun s ω => ω (Sum.inr s))) (Measure.infinitePi fun _ => ν) := by
    have h := iIndepFun_infinitePi (P := fun _ : Fin 10 ⊕ ℕ => ν) (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
    convert h using 1
    funext z
    rcases z with j | s <;> rfl
  have hm : ∀ z, MeasurePreserving (fun ω : Fin 10 ⊕ ℕ → ℝ => ω z)
      (Measure.infinitePi fun _ => ν) ν := measurePreserving_eval_infinitePi _
  rw [lintegral_searchLength (by norm_num) (by norm_num) hind (fun _ => hm _) (fun _ => hm _)]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  [NullSingletonClass ν]

-- 10 earlier offers, third best: mean length 5.
example {X : Fin 10 → Ω → ℝ} {Y : ℕ → Ω → ℝ} (hind : iIndepFun (Sum.elim X Y) μ)
    (hX : ∀ j, MeasurePreserving (X j) μ ν) (hY : ∀ s, MeasurePreserving (Y s) μ ν) :
    ∫⁻ ω, (searchLength 3 X Y ω : ℝ≥0∞) ∂μ = 5 := by
  rw [lintegral_searchLength (by norm_num) (by norm_num) hind hX hY]
  norm_num

-- 3 earlier offers, second best: more than one new offer with probability 1/2.
example {X : Fin 3 → Ω → ℝ} {Y : ℕ → Ω → ℝ} (hind : iIndepFun (Sum.elim X Y) μ)
    (hX : ∀ j, MeasurePreserving (X j) μ ν) (hY : ∀ s, MeasurePreserving (Y s) μ ν) :
    μ.real {ω | (1 : ℕ∞) < searchLength 2 X Y ω} = 1 / 2 := by
  have h := measureReal_lt_searchLength (k := 2) (by norm_num) (by norm_num) hind hX hY 1
  rw [Nat.cast_one] at h
  rw [h]
  norm_num [Nat.choose]

-- 2 earlier offers, best: more than 2 new offers with probability 1/2, infinite mean.
example {X : Fin 2 → Ω → ℝ} {Y : ℕ → Ω → ℝ} (hind : iIndepFun (Sum.elim X Y) μ)
    (hX : ∀ j, MeasurePreserving (X j) μ ν) (hY : ∀ s, MeasurePreserving (Y s) μ ν) :
    μ.real {ω | (2 : ℕ∞) < searchLength 1 X Y ω} = 1 / 2 ∧
      ∫⁻ ω, (searchLength 1 X Y ω : ℝ≥0∞) ∂μ = ∞ := by
  refine ⟨?_, lintegral_searchLength_one (by norm_num) hind hX hY⟩
  have h := measureReal_lt_searchLength le_rfl (by norm_num) hind hX hY 2
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

end MathlibExtTest.Probability.SatisficingSearch
