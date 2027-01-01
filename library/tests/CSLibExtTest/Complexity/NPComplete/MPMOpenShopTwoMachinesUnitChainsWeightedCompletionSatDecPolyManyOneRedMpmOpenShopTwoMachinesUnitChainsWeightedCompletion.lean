/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletionSatDecPolyManyOneRedMpmOpenShopTwoMachinesUnitChainsWeightedCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for the SAT reduction to the two-machine MPM open shop with weighted completion -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion

namespace Test

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MultipurposeFlowShopPrecedenceMakespan (Prec StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)

/-- The reduction as stated. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec :=
  satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsWeightedCompletion

/-- Unpacked: a polynomial-time map sending exactly the satisfiable formulas to yes-instances. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔
      mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (f x) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsWeightedCompletion
  exact ⟨f, hf, fun x => by rw [h x]⟩

/-- With Cook–Levin, every NP problem reduces to the scheduling problem. -/
example (L : DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec :=
  (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans
    satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsWeightedCompletion

-- With a single stage, a job completes one unit after its only operation starts.
private theorem completionTime_one {n : ℕ} (σ : Fin n → Fin 1 → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) σ j = σ j 0 + 1 := by
  unfold completionTime
  rw [Finset.univ_unique, Finset.sup_singleton]
  rfl

/-- One stage `{M_1, M_2}` (the shape the reduction produces), two independent jobs of weight
`1`, and bound `K = 2`. -/
def parallelInst : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([[0, 1]], [1, 1], [], 2)

/-- The same two jobs joined by the chain `0 → 1`. -/
def chainInst : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance :=
  ([[0, 1]], [1, 1], [(0, 1)], 2)

/-- `parallelInst` is a yes-instance: both jobs run at time `0`, one on each machine, so the
total weighted completion time is `1 + 1 = 2`. -/
example : mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode parallelInst) =
    true := by
  have wf : WellFormed parallelInst := by
    refine ⟨by show StagesWellFormed 2 [[0, 1]]; unfold StagesWellFormed; decide,
      by simp [parallelInst], by simp [parallelInst],
      by simp [parallelInst], by simp [parallelInst], by simp [parallelInst], fun i h => ?_⟩
    obtain ⟨_, hb, _⟩ := Relation.TransGen.head'_iff.1 h
    simp [parallelInst] at hb
  have fe : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible parallelInst := by
    change ∃ σ : Fin 2 → Fin 1 → ℕ, ∃ a : Fin 2 → Fin 1 → Fin 2,
      IsMPMOpenShopPrecedenceSchedule 2 [[0, 1]] [] σ a ∧
        ∑ j : Fin 2, [1, 1].get j * completionTime (fun _ _ => 1) σ j ≤ 2
    refine ⟨fun _ _ => 0, fun j _ => j, ⟨⟨fun i s => ?_, fun i s s' h => ?_,
      fun i s i' s' h hm => ?_⟩, fun i k hik => ?_⟩, ?_⟩
    · obtain ⟨_ | _, hs⟩ := s
      · have := i.isLt
        change (i : ℕ) ∈ [0, 1]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · simp at hs
    · exact absurd (Subsingleton.elim (α := Fin 1) s s') h
    · exact (h (Prod.ext hm (Subsingleton.elim (α := Fin 1) s s'))).elim
    · simp [Prec] at hik
    · simp [completionTime_one, Fin.sum_univ_two]
  simp only [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨wf, fe⟩

/-- `chainInst` is well formed: one stage, and the single arc `0 → 1` forms a chain. -/
example : WellFormed chainInst := by
  refine ⟨by show StagesWellFormed 2 [[0, 1]]; unfold StagesWellFormed; decide,
    by simp [chainInst], by simp [chainInst],
    by simp [chainInst], by simp [chainInst], by simp [chainInst], fun i h => ?_⟩
  have inc {i j} (h : Relation.TransGen (fun i j => (i, j) ∈ chainInst.2.2.1) i j) : i < j := by
    induction h with
    | single h => simp [chainInst] at h; omega
    | tail _ h ih => simp [chainInst] at h; omega
  exact lt_irrefl i (inc h)

/-- `chainInst` is a no-instance: job `1` cannot start before job `0` completes, so the total
weighted completion time is at least `1 + 2 = 3 > 2`. -/
example : mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode chainInst) =
    false := by
  simp only [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, fe⟩
  change ∃ σ : Fin 2 → Fin 1 → ℕ, ∃ a : Fin 2 → Fin 1 → Fin 2,
      IsMPMOpenShopPrecedenceSchedule 2 [[0, 1]] [(0, 1)] σ a ∧
        ∑ j : Fin 2, [1, 1].get j * completionTime (fun _ _ => 1) σ j ≤ 2 at fe
  obtain ⟨σ, a, ⟨-, hprec⟩, hcost⟩ := fe
  have h := (completionTime_one σ 0).symm.trans_le (hprec 0 1 (by simp [Prec]) (0 : Fin 1))
  simp [completionTime_one, Fin.sum_univ_two] at hcost
  omega

end Test

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
