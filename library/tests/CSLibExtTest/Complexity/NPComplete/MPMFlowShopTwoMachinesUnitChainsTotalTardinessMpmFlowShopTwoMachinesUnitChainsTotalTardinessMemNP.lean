/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardinessMpmFlowShopTwoMachinesUnitChainsTotalTardinessMemNP

open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
open MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

/-! # Tests for membership of `FMPM2|chains;p_ij=1|ΣT_i` in NP -/

/-- The membership theorem, as stated. -/
example : mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP :=
  mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP

/-- A two-job, two-stage yes-instance with stages `{M_1}`, `{M_2}` and the chain `0 → 1`:
job `0` runs at times `0, 1` and job `1` at times `2, 3`, so `C = (2, 4)`. With due dates
`(1, 2)` the total tardiness is `1 + 2 = 3`. -/
theorem yes_instance : mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
    (bitEncode (([[0], [1]], [1, 2], [(0, 1)], 3) :
      MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)) = true := by
  simp only [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨by unfold StagesWellFormed; decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩, fun i s => 2 * i.val + s.val, fun _ s => ⟨s.val, s.isLt⟩, ?_, by decide⟩
  case refine_2 =>
    unfold IsPrecedenceSchedule IsMPMFlowShopSchedule Prec
    decide
  intro i h
  have aux {a b : ℕ} (p : Relation.TransGen (fun x y => (x, y) ∈ [(0, 1)]) a b) : a < b := by
    induction p with
    | single e => simp at e; omega
    | tail _ e ih => simp at e; omega
  exact lt_irrefl _ (aux h)

/-- One job with one stage `{M_1}` and due date `0` is late by at least one unit, so the bound
`K = 0` gives a no-instance. -/
theorem no_instance : mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
    (bitEncode (([[0]], [0], [], 0) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)) =
      false := by
  simp only [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, a, -, hK⟩
  have h := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hK) ⟨0, by decide⟩ (Finset.mem_univ _)
  have hC : σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ completionTime (fun _ _ => 1) σ ⟨0, by decide⟩ :=
    Finset.le_sup (f := fun u => σ ⟨0, by decide⟩ u + 1) (Finset.mem_univ _)
  change completionTime (fun _ _ => 1) σ ⟨0, by decide⟩ - 0 = 0 at h
  omega

/-- The NP verifier accepts some short certificate for the yes-instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode (([[0], [1]], [1, 2], [(0, 1)], 3) :
        MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)).length ∧
        R (bitEncode (([[0], [1]], [1, 2], [(0, 1)], 3) :
          MPMOpenShopTwoMachinesUnitChainsLateJobsInstance), w) = true := by
  obtain ⟨p, R, hR, h⟩ := mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP
  exact ⟨p, R, hR, (h _).mp yes_instance⟩

/-- A well-formed instance with too small a bound: the verifier accepts no certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([[0]], [0], [], 0) :
        MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)).length →
        R (bitEncode (([[0]], [0], [], 0) :
          MPMOpenShopTwoMachinesUnitChainsLateJobsInstance), w) = false := by
  obtain ⟨p, R, hR, h⟩ := mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  by_contra hr
  have := (h _).mpr ⟨w, hw, Bool.of_not_eq_false hr⟩
  simp [no_instance] at this

/-- Malformed instance (repeated machine sets): the verifier accepts no certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([[0], [0]], [2, 4], [], 0) :
        MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)).length →
        R (bitEncode (([[0], [0]], [2, 4], [], 0) :
          MPMOpenShopTwoMachinesUnitChainsLateJobsInstance), w) = false := by
  obtain ⟨p, R, hR, h⟩ := mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have hno : mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
      (bitEncode (([[0], [0]], [2, 4], [], 0) :
        MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)) = false := by
    simp only [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
      decide_eq_false_iff_not]
    rintro ⟨⟨⟨-, -, hnd⟩, -⟩, -⟩
    simp at hnd
  by_contra hr
  have := (h _).mpr ⟨w, hw, Bool.of_not_eq_false hr⟩
  simp [hno] at this
