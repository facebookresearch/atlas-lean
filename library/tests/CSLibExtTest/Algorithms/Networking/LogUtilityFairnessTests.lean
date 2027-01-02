/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Networking.LogUtilityFairness
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logarithmic optima on shared links

All the displayed optima saturate the links. In each network, exchanging the two proposed
optima produces a feasible direction with a strictly positive sum of proportional gains.
-/

namespace Cslib.Algorithms.Networking.RateNetwork.Tests

private def shared : RateNetwork 1 2 where
  capacity := fun _ => 4
  routing := fun _ _ => 1
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => zero_le_one

private theorem shared_feasible {x : Fin 2 → ℝ} :
    x ∈ shared.feasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 4 := by
  simp [mem_feasible_iff, shared, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- **Two sources sharing one link.** On a link of capacity $4$ used once by each source,
unit weights give the optimum $(2,2)$ and weights $(1,3)$ give $(1,3)$. Neither maximizes
the other objective. -/
public theorem sharedLink_log_optima :
    ∃ N : RateNetwork 1 2, N.capacity = (fun _ => 4) ∧ N.routing = (fun _ _ => 1) ∧
      N.IsUtilityFair (fun _ => weightedLogUtility 1) N.capacityBarrier ![2, 2] ∧
      N.IsUtilityFair (fun s => weightedLogUtility (![1, 3] s)) N.capacityBarrier ![1, 3] ∧
      ¬ N.IsUtilityFair (fun _ => weightedLogUtility 1) N.capacityBarrier ![1, 3] ∧
      ¬ N.IsUtilityFair (fun s => weightedLogUtility (![1, 3] s)) N.capacityBarrier ![2, 2] := by
  have hu (s : Fin 2) : 0 < (![2, 2] : Fin 2 → ℝ) s := by fin_cases s <;> norm_num
  have hw (s : Fin 2) : 0 < (![1, 3] : Fin 2 → ℝ) s := by fin_cases s <;> norm_num
  have huf : ![2, 2] ∈ shared.feasible := by norm_num [shared_feasible]
  have hwf : ![1, 3] ∈ shared.feasible := by norm_num [shared_feasible]
  refine ⟨shared, rfl, rfl, isUtilityFair_log_iff.mpr ?_,
    (isUtilityFair_weightedLog_iff hw).mpr ?_, ?_, ?_⟩
  · refine ⟨huf, hu, fun y hy => ?_⟩
    have hcap := (shared_feasible.mp hy).2.2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · refine ⟨hw, hwf, hw, fun y hy => ?_⟩
    have hcap := (shared_feasible.mp hy).2.2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, div_one]
    linarith
  · intro hmax
    have hgain := (isUtilityFair_log_iff.mp hmax).2.2 _ huf
    norm_num [Fin.sum_univ_two] at hgain
  · intro hmax
    have hgain := ((isUtilityFair_weightedLog_iff hw).mp hmax).2.2.2 _ hwf
    norm_num [Fin.sum_univ_two] at hgain

example : shared.capacityBarrier 0 4 = 0 ∧ shared.capacityBarrier 0 5 = ⊤ ∧
    weightedLogUtility 3 0 = ⊥ := by
  delta capacityBarrier weightedLogUtility
  norm_num [shared]

-- The corner saturates the link, but starving the first source rules out both log optima.
example : ![0, 4] ∈ shared.feasible ∧ ¬ shared.IsProportionallyFair ![0, 4] ∧
    ¬ shared.IsUtilityFair (fun _ => weightedLogUtility 1) shared.capacityBarrier ![0, 4] ∧
    ¬ shared.IsUtilityFair (fun s => weightedLogUtility (![1, 3] s))
      shared.capacityBarrier ![0, 4] := by
  have hnot : ¬ shared.IsProportionallyFair ![0, 4] := by
    intro hf
    have hzero := hf.2.1 0
    norm_num at hzero
  refine ⟨by norm_num [shared_feasible], hnot, fun h => hnot (isUtilityFair_log_iff.mp h), ?_⟩
  intro hmax
  have hw (s : Fin 2) : 0 < (![1, 3] : Fin 2 → ℝ) s := by fin_cases s <;> norm_num
  have hzero := ((isUtilityFair_weightedLog_iff hw).mp hmax).2.2.1 0
  norm_num at hzero

private def parking : RateNetwork 2 3 where
  capacity := fun _ => 6
  routing := ![![1, 1, 0], ![1, 0, 1]]
  capacity_pos := fun _ => by norm_num
  routing_nonneg := by intro l s; fin_cases l <;> fin_cases s <;> norm_num

private theorem parking_feasible {y : Fin 3 → ℝ} :
    y ∈ parking.feasible ↔ (∀ s, 0 ≤ y s) ∧ y 0 + y 1 ≤ 6 ∧ y 0 + y 2 ≤ 6 := by
  simp [mem_feasible_iff, parking, Fin.forall_fin_two, Fin.sum_univ_succ]

/-- **Three-source parking lot.** Two links of capacity $6$ each serve one long flow and one
local flow. Unit weights give the optimum $(2,4,4)$; doubling the long flow's weight gives
$(3,3,3)$. Neither maximizes the other objective. -/
public theorem parkingLot_log_optima :
    ∃ N : RateNetwork 2 3, N.capacity = (fun _ => 6) ∧ N.routing = ![![1, 1, 0], ![1, 0, 1]] ∧
      N.IsUtilityFair (fun _ => weightedLogUtility 1) N.capacityBarrier ![2, 4, 4] ∧
      N.IsUtilityFair (fun s => weightedLogUtility (![2, 1, 1] s)) N.capacityBarrier ![3, 3, 3] ∧
      ¬ N.IsUtilityFair (fun _ => weightedLogUtility 1) N.capacityBarrier ![3, 3, 3] ∧
      ¬ N.IsUtilityFair (fun s => weightedLogUtility (![2, 1, 1] s))
        N.capacityBarrier ![2, 4, 4] := by
  have hu (s : Fin 3) : 0 < (![2, 4, 4] : Fin 3 → ℝ) s := by fin_cases s <;> norm_num
  have hx (s : Fin 3) : 0 < (![3, 3, 3] : Fin 3 → ℝ) s := by fin_cases s <;> norm_num
  have hw (s : Fin 3) : 0 < (![2, 1, 1] : Fin 3 → ℝ) s := by fin_cases s <;> norm_num
  have huf : ![2, 4, 4] ∈ parking.feasible :=
    parking_feasible.mpr ⟨fun s => (hu s).le, by norm_num, by norm_num⟩
  have hxf : ![3, 3, 3] ∈ parking.feasible :=
    parking_feasible.mpr ⟨fun s => (hx s).le, by norm_num, by norm_num⟩
  refine ⟨parking, rfl, rfl, isUtilityFair_log_iff.mpr ?_,
    (isUtilityFair_weightedLog_iff hw).mpr ?_, ?_, ?_⟩
  · refine ⟨huf, hu, fun y hy => ?_⟩
    obtain ⟨-, hleft, hright⟩ := parking_feasible.mp hy
    simp [Fin.sum_univ_succ]
    linarith
  · refine ⟨hw, hxf, hx, fun y hy => ?_⟩
    obtain ⟨-, hleft, hright⟩ := parking_feasible.mp hy
    simp [Fin.sum_univ_succ]
    linarith
  · intro hmax
    have hgain := (isUtilityFair_log_iff.mp hmax).2.2 _ huf
    norm_num [Fin.sum_univ_succ] at hgain
  · intro hmax
    have hgain := ((isUtilityFair_weightedLog_iff hw).mp hmax).2.2.2 _ hxf
    norm_num [Fin.sum_univ_succ] at hgain

end Cslib.Algorithms.Networking.RateNetwork.Tests
