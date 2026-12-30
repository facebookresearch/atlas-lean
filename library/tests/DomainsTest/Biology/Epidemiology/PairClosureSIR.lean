/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PairClosureSIR

/-!
# Tests for the pair closures of the SIR epidemic

Witnesses for the definitions of `Domains.Biology.Epidemiology.PairClosureSIR`:

* an initially infected node is infected at time `0` and an initially recovered node stays
  recovered;
* on the uniform distribution on the states of three nodes, whose single-node marginals are `1 / 3`
  and pair marginals `1 / 9`, the unclustered, Kirkwood and one-step closures all give `1 / 27`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DomainsTest.Biology.Epidemiology.PairClosureSIR

open Domains.Biology.Epidemiology.PairClosureSIR

/-- An initially infected node is infected at time `0`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → State) (ω : Randomness G) (j : V) (h : x₀ j = State.I) :
    infectionTime x₀ ω j = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le j h).trans ?_
  exact (iInf_le _ SimpleGraph.Walk.nil).trans (by simp)

/-- An initially recovered node stays recovered. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → State) (ω : Randomness G) (t : ℝ≥0) (j : V) (h : x₀ j = State.R) :
    stateAt x₀ ω t j = State.R := by
  simp [stateAt, h]

/-- The uniform distribution has uniform marginals. -/
example : HasMarginals (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ _ => 1 / 9)
    (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ _ _ => 1 / 27) := by
  have hc : Fintype.card State = 3 := by decide
  refine ⟨fun _ _ _ => by norm_num, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_,
    fun _ _ => ?_, fun _ _ => ?_⟩ <;> simp [Finset.sum_const, Finset.card_univ, hc]
  all_goals norm_num

example (a b c : State) :
    openClosure (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ => 1 / 3) a b c = 1 / 27 := by
  simp [openClosure]
  norm_num

example (a b c : State) :
    kirkwoodClosure (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ => 1 / 3)
      (fun _ => 1 / 3) (fun _ => 1 / 3) a b c = 1 / 27 := by
  simp [kirkwoodClosure]
  norm_num

example (a b c : State) :
    oneStepClosure (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ _ => 1 / 9) (fun _ => 1 / 3)
      a b c = 1 / 27 := by
  have hc : Fintype.card State = 3 := by decide
  simp [oneStepClosure, Finset.sum_const, Finset.card_univ, hc]
  norm_num

/-- The law of the random elements is a probability measure for `0 < τ`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] {τ : ℝ} (hτ : 0 < τ) :
    IsProbabilityMeasure (law G μ τ) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hτ
  have : IsProbabilityMeasure ((ProbabilityTheory.expMeasure τ).map ENNReal.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).2 inferInstance
  unfold law
  infer_instance

end DomainsTest.Biology.Epidemiology.PairClosureSIR
