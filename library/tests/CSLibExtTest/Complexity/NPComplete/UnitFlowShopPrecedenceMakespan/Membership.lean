/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Membership
import Mathlib.Tactic.FinCases

/-!
# Tests for FLOW SHOP F|p_ij=1;prec|Cmax membership in NP

Concrete instances exercise a feasible schedule with a precedence arc, a tight,
precedence-sensitive negative instance, empty job lists with zero bound and large machine counts,
malformed inputs (zero machines, non-unit lengths, mismatched row sizes, out-of-range arcs,
cycles, and undecodable bitstrings), a noncanonical binary payload, and bounded verification
extracted from `unitFlowShopPrecedenceMakespan_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Membership

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

private def yesInst : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], [(0, 1)], 4)

private def noInst : UnitFlowShopPrecedenceMakespanInstance :=
  (2, [[1, 1], [1, 1]], [(0, 1)], 3)

private theorem yesWellFormed : WellFormed yesInst := by
  refine ⟨by decide, by simp [yesInst, UnitJobs], by simp [yesInst], ?_⟩
  intro j hj
  have hstep : ∀ {x y : Fin 2}, Relation.TransGen (Prec [(0, 1)]) x y → x.1 < y.1 := by
    intro x y h
    induction h with
    | single hxy =>
      simp only [Prec, List.mem_singleton, Prod.mk.injEq] at hxy
      omega
    | tail _ hyz ih =>
      simp only [Prec, List.mem_singleton, Prod.mk.injEq] at hyz
      omega
  exact Nat.lt_irrefl _ (hstep hj)

private theorem yesFeasible : UnitFlowShopPrecedenceMakespanFeasible yesInst := by
  let σ : Fin 2 → Fin 2 → ℕ := fun k j => 2 * j.1 + k.1
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k j₁ j₂ he
    fin_cases k <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [σ] at he ⊢
  · intro k hk j
    fin_cases k <;> fin_cases j <;> simp [σ] at hk ⊢
  · intro i j hij k k'
    simp only [yesInst, Prec, List.mem_singleton, Prod.mk.injEq] at hij
    fin_cases i <;> fin_cases j <;> simp at hij
    fin_cases k <;> fin_cases k' <;> simp [σ]
  · intro k j
    fin_cases k <;> fin_cases j <;> simp [yesInst, σ]

private theorem yesAccepted : unitFlowShopPrecedenceMakespanDec (bitEncode yesInst) = true := by
  classical
  simp only [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨yesWellFormed, yesFeasible⟩

private theorem noInfeasible : ¬ UnitFlowShopPrecedenceMakespanFeasible noInst := by
  rintro ⟨σ, hsched, hK⟩
  have h1 := hsched.2.1 ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have h2 := hsched.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [noInst, Prec])
    ⟨1, by decide⟩ ⟨0, by decide⟩
  have h3 := hsched.2.1 ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have h4 := hK ⟨1, by decide⟩ ⟨1, by decide⟩
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨0, by decide⟩ at h1
  change σ ⟨1, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨0, by decide⟩ ⟨1, by decide⟩ at h2
  change σ ⟨0, by decide⟩ ⟨1, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨1, by decide⟩ at h3
  change σ ⟨1, by decide⟩ ⟨1, by decide⟩ + 1 ≤ 3 at h4
  omega

private theorem noRejected : unitFlowShopPrecedenceMakespanDec (bitEncode noInst) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, noInfeasible]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [], [], 0) : UnitFlowShopPrecedenceMakespanInstance)) = true := by
  classical
  simp only [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by decide, by simp [UnitJobs], by simp, fun j => Fin.elim0 j⟩,
    ⟨fun _ j => Fin.elim0 j, ⟨fun _ j => Fin.elim0 j, fun _ _ j => Fin.elim0 j,
      fun i => Fin.elim0 i⟩, fun _ j => Fin.elim0 j⟩⟩

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2 ^ 100, [], [], 0) : UnitFlowShopPrecedenceMakespanInstance)) = true := by
  classical
  simp only [unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨Nat.pow_pos (by decide), by simp [UnitJobs], by simp, fun j => Fin.elim0 j⟩,
    ⟨fun _ j => Fin.elim0 j, ⟨fun _ j => Fin.elim0 j, fun _ _ j => Fin.elim0 j,
      fun i => Fin.elim0 i⟩, fun _ j => Fin.elim0 j⟩⟩

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [], [(0, 0)], 5) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, WellFormed, PrecWellFormed]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((0, [], [], 1) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, WellFormed]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [[1, 2]], [], 5) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, WellFormed, UnitJobs]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [[1]], [], 5) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, WellFormed, UnitJobs]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [[1, 1]], [(0, 1)], 5) :
        UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitFlowShopPrecedenceMakespanDec, WellFormed, PrecWellFormed]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [[1, 1]], [(0, 0)], 5) :
        UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  have hcyc : ¬ WellFormed (2, [[1, 1]], [(0, 0)], 5) := fun hw =>
    hw.2.2.2 ⟨0, by decide⟩ (Relation.TransGen.single (by simp [Prec]))
  simp [unitFlowShopPrecedenceMakespanDec, hcyc]

example :
    unitFlowShopPrecedenceMakespanDec
      (bitEncode ((2, [[1, 1], [1, 1]], [(0, 1), (1, 0)], 10) :
        UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  have hcyc : ¬ WellFormed (2, [[1, 1], [1, 1]], [(0, 1), (1, 0)], 10) := fun hw =>
    hw.2.2.2 ⟨0, by decide⟩
      (Relation.TransGen.tail
        (Relation.TransGen.single (b := ⟨1, by decide⟩) (by simp [Prec]))
        (by simp [Prec]))
  simp [unitFlowShopPrecedenceMakespanDec, hcyc]

example : unitFlowShopPrecedenceMakespanDec [] = false := by
  have hd : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) [] = none := rfl
  simp [unitFlowShopPrecedenceMakespanDec, hd]

example :
    unitFlowShopPrecedenceMakespanDec
      (delimit [false] ++
        bitEncode (([[1, 1], [1, 1]], [(0, 1)], 4) : List (List ℕ) × List (ℕ × ℕ) × ℕ)) =
      true := by
  classical
  have hd : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance)
      (delimit [false] ++
        bitEncode (([[1, 1], [1, 1]], [(0, 1)], 4) : List (List ℕ) × List (ℕ × ℕ) × ℕ)) =
      some yesInst := rfl
  simp only [unitFlowShopPrecedenceMakespanDec, hd, decide_eq_true_eq]
  exact ⟨yesWellFormed, yesFeasible⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInst).length ∧
      R (bitEncode yesInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode noInst).length →
      R (bitEncode noInst, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unitFlowShopPrecedenceMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp yesAccepted, fun w hw => ?_⟩
  cases hr : R (bitEncode noInst, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [noRejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Membership
