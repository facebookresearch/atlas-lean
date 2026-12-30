/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionSatDecPolyManyOneRedMultipurposeParallelMachinesWeightedCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Tests for the SAT reduction to multipurpose weighted-completion scheduling -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible weight)
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (Operation opLength IsMPMJobShopSchedule MPMWellFormed)

private def instanceAt (K : ℕ) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((2, [[(2, [1, 2])], [(3, [1, 2])]], K), [1, 2])

private theorem wellFormed_eight : WellFormed (instanceAt 8) := by
  unfold WellFormed
    MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan.WellFormed
    MPMWellFormed
  decide

private theorem feasible_eight :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible (instanceAt 8) := by
  refine ⟨fun t => t.1.val + 1, fun _ => 0, ?_, ?_⟩
  · unfold IsMPMJobShopSchedule
      MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs.eligible
      opLength
    decide
  · unfold weight opLength
    decide

example : multipurposeParallelMachinesWeightedCompletionDec (bitEncode (instanceAt 8)) = true := by
  simp [multipurposeParallelMachinesWeightedCompletionDec, bitDecode_bitEncode,
    wellFormed_eight, feasible_eight]

example : multipurposeParallelMachinesWeightedCompletionDec (bitEncode (instanceAt 7)) = false := by
  classical
  simp only [multipurposeParallelMachinesWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, _, σ, _, hc⟩
  have hb : (∑ t : Operation (instanceAt 7).1, weight (instanceAt 7) t.1 *
      opLength (instanceAt 7).1 t) = 8 := by
    unfold weight opLength
    decide
  have hle : (∑ t : Operation (instanceAt 7).1, weight (instanceAt 7) t.1 *
      opLength (instanceAt 7).1 t) ≤ ∑ t : Operation (instanceAt 7).1,
        weight (instanceAt 7) t.1 * (σ t + opLength (instanceAt 7).1 t) :=
    Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  change _ ≤ 7 at hc
  omega

private theorem positive_sat : Cslib.CookLevin.CNFSat [[(0, true)]] := by
  refine ⟨fun _ => true, ?_⟩
  simp

private theorem contradictory_unsat : ¬ Cslib.CookLevin.CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  have hp := hv [(0, true)] (by simp)
  have hn := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hp hn
  obtain ⟨x, b, ⟨rfl, rfl⟩, hp⟩ := hp
  obtain ⟨x, b, ⟨rfl, rfl⟩, hn⟩ := hn
  exact Bool.noConfusion (hp.symm.trans hn)

-- The same polynomial-time map accepts a satisfiable formula and rejects an inconsistent one.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipurposeParallelMachinesWeightedCompletionDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)]])) = true ∧
    multipurposeParallelMachinesWeightedCompletionDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_multipurposeParallelMachinesWeightedCompletion
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he]
    simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
      Cslib.CookLevin.encodeCNF_injective.eq_iff, positive_sat]
  · rw [← he]
    simp [Cslib.CookLevin.satDec, Cslib.CookLevin.SATLang, Cslib.CookLevin.IsSATEncoded,
      Cslib.CookLevin.encodeCNF_injective.eq_iff, contradictory_unsat]
