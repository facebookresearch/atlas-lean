/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockRecoveryMemNP

/-!
# DEADLOCK RECOVERY NP membership tests

The tests take two processes, of costs `5` and `2`, deadlocked on two resources. Every verifier
that has the property `deadlockRecovery_mem_NP` provides accepts some certificate on an encoding
that writes the cost `5` with a non-canonical payload when the abort budget is `2`, and rejects
every certificate within its length bound when the budget is `1`; `deadlockRecovery_mem_NP`
provides a polynomial-time verifier with that property.
-/

namespace CSLibExtTest.Complexity.NPComplete.DeadlockRecoveryMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
open Cslib.Algorithms.Concurrency.DeadlockDetection

/-- Bounds `3` and `1`; process `0`, of cost `5`, holds `(2, 0)` and requests `(0, 1)`; process
`1`, of cost `2`, holds `(1, 1)` and requests `(2, 0)`; abort budget `K`. -/
private abbrev twoI (K : ℕ) : DeadlockRecoveryInstance :=
  ([3, 1], [(5, [2, 0], [0, 1]), (2, [1, 1], [2, 0])], K)

-- Aborting process `1` lets process `0` finish.
/-- With budget `2` the instance is a yes-instance. -/
private theorem twoI_two : deadlockRecoveryDec (bitEncode (twoI 2)) = true := by
  have hwf : WellFormed (twoI 2) := by
    unfold WellFormed
    decide
  have hfeas : DeadlockRecoveryFeasible (twoI 2) :=
    ⟨{1}, by decide, [0], by decide, by decide, by decide⟩
  simpa [deadlockRecoveryDec] using And.intro hwf hfeas

-- No process can be aborted, and neither process can proceed from the free amounts `(0, 0)`.
-- The outline follows the private `pair_infeasible_one` of
-- `tests/CSLibExtTest/Complexity/NPComplete/DeadlockRecoveryDefs.lean`.
/-- With budget `1` the instance is a no-instance. -/
private theorem twoI_one : deadlockRecoveryDec (bitEncode (twoI 1)) = false := by
  simp only [deadlockRecoveryDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨A, hA, L, -, hL, hred⟩
  have hA0 : ∀ A : Finset (Fin 2), ∑ q ∈ A, cost (twoI 1) q ≤ 1 → A = ∅ := by decide
  rw [hA0 A hA] at hL hred
  have hstuck : ∀ q : Fin 2, ¬ (state (twoI 1)).request q ≤ free (twoI 1) ∅ := by decide
  have h0 := (hL ⟨0, by decide⟩).mpr (Finset.notMem_empty _)
  rw [hred.eq_nil fun q _ => hstuck q] at h0
  exact List.not_mem_nil h0

/-- The encoding of `twoI 2` with the cost `5` of process `0` written as the payload
`[true, false]`, which decodes to `5` but is not the canonical binary `[true, false, true]`. -/
private def twoRaw : List Bool :=
  delimit (bitEncode ([3, 1] : List ℕ)) ++
    (delimit (delimit (delimit [true, false] ++ bitEncode (([2, 0], [0, 1]) : List ℕ × List ℕ)) ++
      bitEncode ([(2, [1, 1], [2, 0])] : List (ℕ × List ℕ × List ℕ))) ++
    bitEncode (2 : ℕ))

private theorem twoRaw_decode :
    bitDecode (α := DeadlockRecoveryInstance) twoRaw = some (twoI 2) :=
  rfl

example : twoRaw ≠ bitEncode (twoI 2) := by decide

/-- A verifier `R` with the property of `deadlockRecovery_mem_NP` for the polynomial `p` accepts
some certificate on `twoRaw` and rejects every certificate within the bound on the encoding of
`twoI 1`. -/
private theorem verifier_on_twoI (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : ∀ x, deadlockRecoveryDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) :
    (∃ w : List Bool, R (twoRaw, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoI 1)).length →
        R (bitEncode (twoI 1), w) = false := by
  constructor
  · have hdec : deadlockRecoveryDec twoRaw = true := by
      have h := twoI_two
      rw [deadlockRecoveryDec, bitDecode_bitEncode] at h
      rw [deadlockRecoveryDec, twoRaw_decode]
      exact h
    obtain ⟨w, -, hw⟩ := (hR twoRaw).mp hdec
    exact ⟨w, hw⟩
  · intro w hw
    by_contra hne
    have hdec := (hR _).mpr ⟨w, hw, by simpa using hne⟩
    rw [twoI_one] at hdec
    exact Bool.false_ne_true hdec

/-- `deadlockRecovery_mem_NP` provides a polynomial `p` and a polynomial-time verifier `R` with
the property of `verifier_on_twoI`, and that `R` accepts some certificate on `twoRaw`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∀ x, deadlockRecoveryDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
      ∃ w : List Bool, R (twoRaw, w) = true := by
  obtain ⟨p, R, hpoly, hR⟩ := deadlockRecovery_mem_NP
  exact ⟨p, R, hpoly, hR, (verifier_on_twoI p R hR).1⟩

end CSLibExtTest.Complexity.NPComplete.DeadlockRecoveryMemNP
