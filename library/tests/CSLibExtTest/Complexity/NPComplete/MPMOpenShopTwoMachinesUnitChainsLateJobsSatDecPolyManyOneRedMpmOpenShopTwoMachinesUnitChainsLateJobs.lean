/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsSatDecPolyManyOneRedMpmOpenShopTwoMachinesUnitChainsLateJobs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the SAT reduction to the two-machine MPM open shop with unit chains and late jobs -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs.Test

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

/-- The reduction as stated. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    mpmOpenShopTwoMachinesUnitChainsLateJobsDec :=
  satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsLateJobs

/-- Unpacked: a polynomial-time map sending exactly the satisfiable formulas to yes-instances. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔
      mpmOpenShopTwoMachinesUnitChainsLateJobsDec (f x) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsLateJobs
  exact ⟨f, hf, fun x => by rw [h x]⟩

/-- With Cook–Levin, every NP problem reduces to the scheduling problem. -/
example (L : DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L mpmOpenShopTwoMachinesUnitChainsLateJobsDec :=
  (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL).trans
    satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsLateJobs

/-- One stage on `M_1`, a two-job chain `0 → 1` with due dates `1, 2`, and bound `K = 0`. -/
def chainInst : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance := ([[0]], [1, 2], [(0, 1)], 0)

/-- The chain instance is a yes-instance: run the jobs in order on `M_1`, none is late. -/
example : mpmOpenShopTwoMachinesUnitChainsLateJobsDec (bitEncode chainInst) = true := by
  have one (s : Fin chainInst.1.length) : s.val = 0 := Nat.lt_one_iff.mp s.isLt
  have wf : WellFormed chainInst := by
    refine ⟨⟨by simp [chainInst], by simp [chainInst], by simp [chainInst]⟩, by simp [chainInst],
      ⟨by simp [chainInst], by simp [chainInst], by simp [chainInst], by simp [chainInst], ?_⟩⟩
    have inc {i j} (h : Relation.TransGen (fun i j => (i, j) ∈ chainInst.2.2.1) i j) :
        i < j := by
      induction h with
      | single h => simp [chainInst] at h; omega
      | tail _ h ih => simp [chainInst] at h; omega
    exact fun i h => lt_irrefl i (inc h)
  let σ : Fin chainInst.2.1.length → Fin chainInst.1.length → ℕ := fun j _ => j.val
  have hc (j) : completionTime (fun _ _ => 1) σ j = j.val + 1 := by
    simp only [completionTime, σ]
    exact Finset.sup_const ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ _
  have fe : MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible chainInst := by
    refine ⟨σ, fun _ _ => 0, ⟨⟨fun i s => ?_, fun i s s' h => ?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨_ | _, hs⟩ := s
      · simp [chainInst]
      · simp [chainInst] at hs
    · exact (h (Fin.ext ((one s).trans (one s').symm))).elim
    · intro i s i' s' h _
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [σ, Finset.mem_Ico] at hx hy
      exact h (Prod.ext (Fin.ext (show i.val = i'.val by omega)) (Fin.ext ((one s).trans (one s').symm)))
    · intro i k hik s
      simp only [MultipurposeFlowShopPrecedenceMakespan.Prec, chainInst, List.mem_singleton,
        Prod.mk.injEq] at hik
      rw [hc]
      simp only [σ]
      omega
    · simp only [hc]
      decide
  simp only [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wf, fe⟩

/-- An instance without stages is malformed, hence a no-instance. -/
example : mpmOpenShopTwoMachinesUnitChainsLateJobsDec
    (bitEncode (([], [1], [], 1) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)) = false := by
  simp only [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact fun h => h.1.1.1 rfl

/-- A single job due at `0` is always late, so the bound `K = 0` fails. -/
example : mpmOpenShopTwoMachinesUnitChainsLateJobsDec
    (bitEncode (([[0]], [0], [], 0) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)) =
      false := by
  simp only [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, a, -, h⟩
  refine absurd h (not_le.mpr (Finset.card_pos.mpr ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := Finset.le_sup (f := fun s => σ ⟨0, Nat.zero_lt_one⟩ s + 1)
    (Finset.mem_univ ⟨0, Nat.zero_lt_one⟩)
  exact lt_of_lt_of_le (Nat.succ_pos _) this

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs.Test
