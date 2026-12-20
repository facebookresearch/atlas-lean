/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The jump-and-holding-time construction of a minimal continuous-time Markov chain

Jump probabilities and holding-time laws from a rate matrix, the jump times and explosion time of
a jump-chain and holding-time trajectory, the minimal chain's path with a cemetery state after
explosion (`minimalCTMCPath`), and the law of the inputs (`HasMinimalCTMCInputLaw`). These keep
the names they had in `WantedExt.Probability.MinimalCTMCWanted`, which states the existence of the
minimal chain and re-exports this module.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Jump probabilities, with an absorbing identity row when the exit rate is zero. -/
noncomputable def minimalCTMCJumpProbability {I : Type*} (Q : I → I → ℝ)
    (q : I → ℝ≥0) (i j : I) : ℝ≥0∞ := by
  classical
  exact if q i = 0 then if i = j then 1 else 0
    else if i = j then 0 else ENNReal.ofReal (Q i j / (q i : ℝ))

/-- The holding-time law on extended nonnegative times; zero rate gives an infinite hold. -/
noncomputable def minimalCTMCHoldingMeasure (r : ℝ≥0) : Measure ℝ≥0∞ :=
  if r = 0 then Measure.dirac ∞ else (expMeasure (r : ℝ)).map ENNReal.ofReal

/-- The nth jump time is the sum of the first n holding times; the zeroth jump time is zero. -/
noncomputable def minimalCTMCJumpTime {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ω.2 k

/-- The explosion time is the supremum of the jump times, with value infinity when they are
unbounded. -/
noncomputable def minimalCTMCExplosionTime {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) : ℝ≥0∞ :=
  ⨆ n, minimalCTMCJumpTime ω n

/-- At time $t$, the path is the chain state at the least index $n$ with $J_n\le t<J_{n+1}$, where
$J_n$ is the nth jump time. If there is no such index, the path is the cemetery state
`Sum.inr ()`. -/
noncomputable def minimalCTMCPath {I : Type*}
    (ω : (ℕ → I) × (ℕ → ℝ≥0∞)) (t : ℝ≥0) : I ⊕ Unit := by
  classical
  exact if h : ∃ n, minimalCTMCJumpTime ω n ≤ (t : ℝ≥0∞) ∧
      (t : ℝ≥0∞) < minimalCTMCJumpTime ω (n + 1)
    then Sum.inl (ω.1 (Nat.find h)) else (Sum.inr ())

/-- Finite-dimensional jump-chain laws and conditional independence of the holding times
given the whole jump chain. The latter is expressed by integration over every measurable
event of jump-chain trajectories, rather than by unconditional independence of the clocks. -/
def HasMinimalCTMCInputLaw {I : Type*} [MeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0) (ρ : ProbabilityMeasure I)
    (μ : Measure ((ℕ → I) × (ℕ → ℝ≥0∞))) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ (n : ℕ) (y : Fin (n + 1) → I),
    μ {ω | ∀ k : Fin (n + 1), ω.1 k = y k} =
      (ρ : Measure I) {y 0} *
        ∏ k : Fin n, minimalCTMCJumpProbability Q q (y k.castSucc) (y k.succ)) ∧
  (∀ (n : ℕ) (B : Fin n → Set ℝ≥0∞), (∀ k, MeasurableSet (B k)) →
    ∀ A : Set (ℕ → I), MeasurableSet A →
      μ {ω | ω.1 ∈ A ∧ ∀ k : Fin n, ω.2 k ∈ B k} =
        ∫⁻ y in A, ∏ k : Fin n, minimalCTMCHoldingMeasure (q (y k)) (B k)
          ∂(μ.map Prod.fst))

end ProbabilityTheory
