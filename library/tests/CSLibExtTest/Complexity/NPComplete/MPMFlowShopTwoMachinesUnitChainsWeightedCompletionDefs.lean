/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan
  (IsPrecedenceSchedule IsMPMFlowShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance) :
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- A job completes no earlier than one unit after any of its operations starts. -/
private theorem le_completion {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
  Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)

/-- A two-machine environment with nonempty machine sets and duplicate-free arcs, each from a
smaller to a larger job and with distinct sources and targets, is well formed. -/
private theorem wf_of (μ : List (List ℕ)) (hμ : StagesWellFormed 2 μ ∧ ∀ M ∈ μ, M ≠ [])
    (v : List ℕ) (chains : List (ℕ × ℕ)) (K : ℕ)
    (hc : chains.Nodup ∧ (∀ a ∈ chains, a.1 < v.length ∧ a.2 < v.length) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.1 = b.1 → a = b) ∧
      (∀ a ∈ chains, ∀ b ∈ chains, a.2 = b.2 → a = b) ∧ ∀ a ∈ chains, a.1 < a.2) :
    WellFormed (μ, v, chains, K) :=
  ⟨hμ.1, hμ.2, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, acyclic_of_increasing _ hc.2.2.2.2⟩⟩

/-- The instance type. -/
private abbrev Inst : Type := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance

/-- One stage on machine `0` and one job. -/
private abbrev yesI : Inst := ([[0]], [1], [], 1)

/-- One stage on machine `0` and one job, with a tighter target. -/
private abbrev noI : Inst := ([[0]], [1], [], 0)

/-- One stage on either machine and two jobs, unordered. -/
private abbrev freeI : Inst := ([[0, 1]], [1, 1], [], 2)

/-- One stage on either machine and two jobs, chained `0 → 1`. -/
private abbrev chainI : Inst := ([[0, 1]], [1, 1], [(0, 1)], 2)

/-- One job of weight `1` completes at `1`: accepted with `K = 1`. -/
example : mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode yesI) = true := by
  have hw : WellFormed yesI := wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide)
  have hf : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible yesI :=
    ⟨fun _ _ => 0, fun _ _ => 0,
      by
        unfold IsPrecedenceSchedule IsMPMFlowShopSchedule completionTime Prec
        decide,
      by decide⟩
  simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- One job of weight `1` completes at `1` at the earliest, above `K = 0`: rejected. -/
private theorem one_infeasible :
    ¬ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible noI := by
  rintro ⟨σ, a, -, hc⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨0, by decide⟩)).trans hc
  simp at hs h0
  omega

/-- The decision problem rejects the well-formed one-job instance. -/
example : WellFormed noI ∧
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode noI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      one_infeasible]⟩

/-- Without a chain both unit-weight jobs complete at `1`: total `2`. -/
example : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible freeI :=
  ⟨fun _ _ => 0, ![![0], ![1]],
    by
      unfold IsPrecedenceSchedule IsMPMFlowShopSchedule completionTime Prec
      decide,
    by decide⟩

/-- With the chain `0 → 1` the jobs complete at `1` and `2` at the earliest: `3 > 2`. -/
private theorem chained_infeasible :
    ¬ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible chainI := by
  rintro ⟨σ, a, hS, hc⟩
  have h01 := hS.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec]) ⟨0, by decide⟩
  have h0 := le_completion σ ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := le_completion σ ⟨1, by decide⟩ ⟨0, by decide⟩
  have hs := (Finset.sum_le_sum_of_subset (f := fun j => _)
    (Finset.subset_univ {⟨0, by decide⟩, ⟨1, by decide⟩})).trans hc
  rw [Finset.sum_pair (by decide)] at hs
  simp at hs h0 h1 h01
  omega

/-- The decision problem rejects the well-formed chained instance. -/
example : WellFormed chainI ∧
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode chainI) = false :=
  ⟨wf_of _ (by unfold StagesWellFormed; decide) _ _ _ (by decide),
    by simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
      chained_infeasible]⟩

/-- A machine index outside `0, 1` is malformed, although the job can use machine `0`. -/
example : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible ([[0, 2]], [1], [], 1) ∧
    ¬ WellFormed (([[0, 2]], [1], [], 1) : Inst) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0,
    by
      unfold IsPrecedenceSchedule IsMPMFlowShopSchedule completionTime Prec
      decide,
    by decide⟩, ?_⟩
  rintro ⟨⟨-, h, -⟩, -⟩
  exact absurd (h [0, 2] (by simp) 2 (by simp)) (by decide)

/-- Two stages with the same machine set are malformed. -/
example : ¬ WellFormed (([[0], [0]], [1], [], 1) : Inst) := by
  rintro ⟨⟨-, -, h⟩, -⟩
  exact absurd h (by decide)

/-- A repeated arc is malformed. -/
example : ¬ WellFormed (([[0, 1]], [1, 1], [(0, 1), (0, 1)], 2) : Inst) := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
