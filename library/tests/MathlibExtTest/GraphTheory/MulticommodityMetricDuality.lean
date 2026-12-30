/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MulticommodityMetricDuality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Metric duality with unreachable pairs, shared capacities and a strict flow–cut gap -/

namespace MetricFlowTest

open MathlibExt.GraphTheory.MetricFlow SimpleGraph Finset
open scoped NNReal ENNReal

private abbrev emptyG : SimpleGraph (Fin 2) := ⊥
private def emptyNet (d : ℝ≥0) : Network emptyG Unit where
  capacity _ := 0
  source _ := 0
  target _ := 1
  demand _ := d

private theorem no_walk : ¬ emptyG.Reachable 0 1 := by
  rintro ⟨p⟩; have eq := (SimpleGraph.reachable_bot.mp ⟨p⟩); exact (by decide : (0 : Fin 2) ≠ 1) eq

-- At zero edge lengths an unreachable pair still has infinite distance. Multiplication
-- by zero demand must annihilate infinity, not obstruct an otherwise feasible routing.
example : Routable (emptyNet 0) 1 ∧ ¬ Routable (emptyNet 1) 1 := by
  constructor
  · apply (japanese_theorem _).mpr; intro w; simp [emptyNet]
  · intro h; have bad := (japanese_theorem _).mp h (fun _ ↦ 0)
    dsimp only [emptyNet] at bad
    rw [show emptyG.weightedDist (fun _ ↦ 0) 0 1 = ⊤ from
      (weightedDist_eq_top_iff _).mpr no_walk] at bad
    simp [edgeCost] at bad

private abbrev lineG : SimpleGraph (Fin 2) := ⊤
private def bridge : Network lineG Bool where
  capacity _ := 6
  source i := if i then 0 else 1
  target i := if i then 1 else 0
  demand i := if i then 1 else 2

-- Opposite commodities share the same undirected capacity. The single edge can carry
-- both demands twice (2+4=6), not six times separately in each direction.
private theorem bridge_cost (w : Sym2 (Fin 2) → ℝ≥0) : edgeCost bridge w = 6 * w s(0, 1) := by
  let edge : lineG.edgeSet := ⟨s(0, 1), by decide⟩
  have unique (e : lineG.edgeSet) : e = edge := by
    apply Subtype.ext; obtain ⟨z, h⟩ := e; induction z using Sym2.inductionOn with
    | _ u v =>
      change u ≠ v at h; change s(u, v) = s(0, 1)
      fin_cases u <;> fin_cases v <;> first | contradiction | decide
  change (∑ e : lineG.edgeSet, 6 * w e.val) = _
  rw [Finset.sum_eq_single edge]
  · exact fun e _ ne ↦ (ne (unique e)).elim
  · simp

example : IsGreatest {lam | Routable bridge lam} 2 := by
  have demand (w : Sym2 (Fin 2) → ℝ≥0) : demandCost bridge w = 3 * w s(0, 1) := by
    simp only [demandCost, Fintype.sum_bool, bridge, ite_true, Bool.false_eq_true,
      ite_false, one_mul]
    rw [show s((1 : Fin 2), 0) = s(0, 1) from Sym2.eq_swap]; ring
  have pos : ∃ i, bridge.source i ≠ bridge.target i ∧ 0 < bridge.demand i :=
    ⟨true, by decide, by norm_num [bridge]⟩
  obtain ⟨D, hD, unit, _, val⟩ := optimal_bounded_semimetric bridge pos
  have max := (concurrent_metric_duality bridge pos).1
  rw [demand] at unit; rw [(concurrent_metric_duality bridge pos).2] at val
  rw [← val, bridge_cost] at max
  have val' : 6 * D s(0, 1) = 2 := by
    apply NNReal.eq; have hu := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) unit; push_cast at hu ⊢; linarith
  rwa [val'] at max

-- Every shore inequality holds on K_{2,3}, but a unit concurrent routing is impossible.
example [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    ¬ Routable oddSpindle 1 ∧ ∀ S : Finset (Fin 2 ⊕ Fin 3),
      demandCost oddSpindle (cutDistance S) ≤ edgeCost oddSpindle (cutDistance S) := by
  obtain ⟨best, cut⟩ := oddSpindle_gap
  constructor
  · intro h; have le := NNReal.coe_le_coe.mpr (best.2 h); norm_num at le
  · intro S; by_cases zero : demandCost oddSpindle (cutDistance S) = 0
    · simp [zero]
    · have pos := pos_iff_ne_zero.mpr zero
      exact (one_le_div₀ pos).mp (cut.2 ⟨S, pos, rfl⟩)

-- Positive demand at a repeated terminal can have arbitrarily large throughput; the
-- unit-demand-cost slice of the semimetric problem is empty, not an attained minimum.
example : let N : Network emptyG Unit := {emptyNet 3 with target := fun _ ↦ 0}
    (∀ lam, Routable N lam) ∧ metricValues N = ∅ := by
  intro N
  exact routable_all_of_no_positive_separated_demand N (by simp [N, emptyNet])

-- The optimal normalized semimetric on the bridge also gives a bundled pseudometric.
example : ∃ m : PseudoMetric (Fin 2) ℝ≥0, 3 * m 0 1 = 1 := by
  obtain ⟨D, hD, unit, _, _⟩ := optimal_bounded_semimetric bridge
    ⟨true, by decide, by norm_num [bridge]⟩
  obtain ⟨m, hm⟩ := (isSemimetric_iff_pseudoMetric D).mp hD
  refine ⟨m, ?_⟩
  simp only [demandCost, Fintype.sum_bool, bridge, ite_true, Bool.false_eq_true,
    ite_false, one_mul] at unit
  rw [hm]
  rw [show s((1 : Fin 2), 0) = s(0, 1) from Sym2.eq_swap] at unit
  calc
    _ = D s(0, 1) + 2 * D s(0, 1) := by ring
    _ = 1 := unit

-- A single cut distance, on any finite vertex type, is realized with the actual ℓ₁ distance.
example {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∃ k : ℕ, ∃ F : V → PiLp 1 (fun _ : Fin k ↦ ℝ),
      ∀ u v, (cutDistance S s(u, v) : ℝ) = dist (F u) (F v) := by
  apply (cut_cone_iff_piLp_one _).mp
  refine ⟨fun T ↦ if S = T then 1 else 0, ?_⟩
  funext e; simp [cutCombination, ite_mul]

-- The only pair has unit demand even when the cut contains its target rather than its source.
-- With no supply edges this cut forces the maximum concurrent flow to vanish.
example : maximumConcurrentFlow (emptyNet 1) = 0 := by
  have uniform : IsUniformDemand (emptyNet 1) := by
    intro u v ne
    fin_cases u <;> fin_cases v <;> first | contradiction | norm_num [emptyNet, Sym2.eq_iff]
  have dem : separatedDemand (emptyNet 1) {1} = 1 := by
    rw [separatedDemand_of_uniform _ uniform]
    norm_num [Finset.card_compl]
  have bound := (flow_cut_weak_duality (emptyNet 1) (by intro; exact zero_ne_one)
    (by simp [emptyNet])).1 {1} (by rw [dem]; norm_num)
  rw [dem, mul_one] at bound
  simpa [edgeCost, emptyNet] using bound

-- The strict gap is the cut ratio divided by the throughput, not its reciprocal.
example [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    ∃ h : 0 < maximumConcurrentFlow oddSpindle, flowCutGap oddSpindle h = 4 / 3 := by
  obtain ⟨best, cut⟩ := oddSpindle_gap
  have h : 0 < maximumConcurrentFlow oddSpindle := by
    rw [maximumConcurrentFlow, best.csSup_eq]
    norm_num
  refine ⟨h, ?_⟩
  unfold flowCutGap sparsestCutRatio maximumConcurrentFlow separatedDemand
  rw [best.csSup_eq, cut.csInf_eq]
  norm_num

end MetricFlowTest
