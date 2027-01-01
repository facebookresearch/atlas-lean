/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TypeGraphHittingTimeLimit
import Mathlib.Tactic.NormNum

/-! Check two centred tail probabilities for a target with an outgoing edge and root deaths. -/

open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace DomainsTest.Biology.CancerGenomics.TypeGraphHittingTimeLimit

-- Type 1, not the terminal vertex of the path 0 → 1 → 2, is the target.
private def model : Model (Fin 3) where
  graph := Digraph.pathGraph 2
  root := 0
  target := 1
  birth i := if i = 0 then 2 else 0
  death i := if i = 0 then 1 else 0
  trans _ _ := 1

private lemma assumptions : model.Assumptions where
  acyclic := Digraph.pathGraph_isAcyclic _
  root_ne_target := by decide
  rootFitness_pos := by norm_num [Model.rootFitness, Model.fitness, model]
  fitness_lt := by
    intro x hx _
    change x ≠ 0 at hx
    norm_num [Model.rootFitness, Model.fitness, model, hx]

example : model.graph.Adj model.target 2 := by change (2 : ℕ) = 1 + 1; decide

private noncomputable def rates (k : ℕ) (_ : Fin 3) : ℝ≥0 := (1 / 2) ^ k

private lemma limit_for (z : ℕ) (t : ℝ) :
    Tendsto (fun k => (model.withSeeding (rates k)).inputMeasure.real
        {ω | ENNReal.ofReal ((model.withSeeding (rates k)).centring + t) <
          (model.withSeeding (rates k)).hittingTime z ω}) atTop (𝓝 (hittingLimit 2 1 z t)) := by
  classical
  have hs : Tendsto rates atTop (𝓝 0) := tendsto_pi_nhds.mpr fun _ =>
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have parents : model.graph.parentsOf model.target = {0} := by
    ext i
    rw [Digraph.mem_parentsOf, Finset.mem_singleton, Fin.ext_iff]
    change 1 = i.val + 1 ↔ i.val = 0
    omega
  have hw (k : ℕ) : 0 < (model.withSeeding (rates k)).totalWeight model.target := by
    rw [model.totalWeight_withSeeding_target assumptions.acyclic assumptions.root_ne_target,
      parents, Finset.sum_singleton]
    simp [model, Model.growthAmplitude, rates]
  simpa [model] using tendsto_hittingTime model assumptions z rates hs hw t

example : Tendsto (fun k => (model.withSeeding (rates k)).inputMeasure.real
    {ω | ENNReal.ofReal (model.withSeeding (rates k)).centring <
      (model.withSeeding (rates k)).hittingTime 2 ω}) atTop (𝓝 (9 / 16 : ℝ)) := by
  convert limit_for 2 0 using 1 <;> norm_num [hittingLimit]

example : Tendsto (fun k => (model.withSeeding (rates k)).inputMeasure.real
    {ω | ENNReal.ofReal ((model.withSeeding (rates k)).centring + Real.log 3) <
      (model.withSeeding (rates k)).hittingTime 1 ω}) atTop (𝓝 (5 / 8 : ℝ)) := by
  convert limit_for 1 (Real.log 3) using 1
  norm_num [hittingLimit, Real.exp_log]

end DomainsTest.Biology.CancerGenomics.TypeGraphHittingTimeLimit
