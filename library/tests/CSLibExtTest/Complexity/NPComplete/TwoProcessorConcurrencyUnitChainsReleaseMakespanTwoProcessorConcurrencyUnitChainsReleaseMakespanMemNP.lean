/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanTwoProcessorConcurrencyUnitChainsReleaseMakespanMemNP

/-!
# Two-processor UET concurrent scheduling with chains and release dates: NP membership tests

The tests cover a feasible instance using a precedence pair, a release date and a task of size
`2`; an instance whose release date misses the deadline; an instance where two tasks of size `2`
cannot share the only time slot; malformed instances (a task with two immediate successors, a
size `3`, no tasks, a missing release date) and a decoding failure. They also extract the
verifier promised by NP membership and check it on bounded certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanTwoProcessorConcurrencyUnitChainsReleaseMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling (Task req bound running)
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (Prec)
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingForestPrecedence
  (ImmediatePredecessor)

/-- Two processors, sizes `1, 1, 2`, deadline `3`, task `0` before task `1`, and task `1`
released at time `1`. -/
private abbrev yesInst : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance :=
  (((2, 1, [2], [[1], [1], [2]], 3), [(0, 1)]), [0, 1, 0])

/-- Task `1` is released at time `2`, too late for deadline `2`. -/
private abbrev lateInst : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance :=
  (((2, 1, [2], [[1], [1]], 2), []), [0, 2])

/-- Two tasks of size `2` cannot share the only time slot. -/
private abbrev fullInst : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance :=
  (((2, 1, [2], [[2], [2]], 1), []), [0, 0])

private theorem yes_wellFormed : WellFormed yesInst := by
  have base : MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling.WellFormed
      yesInst.1.1 := by
    unfold MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling.WellFormed
    decide
  refine ⟨⟨base, by decide, ?_⟩, rfl, rfl, rfl, by unfold req; decide, ?_, by decide, rfl⟩
  · refine { irrefl := fun a h => ?_, trans := fun a b c hab hbc => ?_ }
    · simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
      omega
    · simp only [Prec, List.mem_singleton, Prod.mk.injEq] at hab hbc
      omega
  · refine ⟨fun t a b ha hb => ?_, fun t a b ha hb => ?_⟩
    · have h₁ := ha.1
      have h₂ := hb.1
      simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact Fin.ext (by omega)
    · have h₁ := ha.1
      have h₂ := hb.1
      simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact Fin.ext (by omega)

private def yesSchedule : Task yesInst.1.1 → ℕ := fun t =>
  if t.val = 0 then 1 else if t.val = 1 then 2 else 0

private theorem yes_idle (u : ℕ) (hu : 3 ≤ u) : running yesInst.1.1 yesSchedule u = ∅ := by
  unfold running
  rw [Finset.filter_eq_empty_iff]
  intro t _
  unfold yesSchedule
  split
  · omega
  · split <;> omega

private theorem yes_feasible :
    TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible yesInst := by
  refine ⟨yesSchedule, fun t => ?_, fun t => ?_, fun u => ?_, ?_, fun u k hk => ?_⟩
  · unfold releaseDate yesSchedule
    revert t
    decide
  · unfold yesSchedule
    revert t
    decide
  · rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u by omega) with rfl | rfl | rfl | hu
    · decide
    · decide
    · decide
    · simp [yes_idle u hu]
  · unfold Prec
    decide
  · have hk0 : k = 0 := by change k < 1 at hk; omega
    subst k
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u by omega) with rfl | rfl | rfl | hu
    · decide
    · decide
    · decide
    · simp [yes_idle u hu]

private theorem yes_accepted :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode yesInst) = true := by
  classical
  simp only [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨yes_wellFormed, yes_feasible⟩

private theorem late_infeasible :
    ¬ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible lateInst := by
  rintro ⟨σ, hr, hd, -, -, -⟩
  have h₁ : 2 ≤ σ ⟨1, by decide⟩ := hr ⟨1, by decide⟩
  have h₂ : σ ⟨1, by decide⟩ + 1 ≤ 2 := hd ⟨1, by decide⟩
  omega

private theorem late_rejected :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode lateInst) = false := by
  classical
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, late_infeasible]

private theorem full_infeasible :
    ¬ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible fullInst := by
  rintro ⟨σ, -, hd, -, -, hs⟩
  have hall : running fullInst.1.1 σ 0 = Finset.univ := by
    ext t
    have : σ t + 1 ≤ 1 := hd t
    simp only [running, Finset.mem_filter_univ, Finset.mem_univ, iff_true]
    omega
  have h := hs 0 0 (by decide)
  rw [hall] at h
  revert h
  decide

private theorem full_rejected :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode fullInst) = false := by
  classical
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, full_infeasible]

private theorem malformed_rejected (i : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)
    (h : ¬ WellFormed i) :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode i) = false := by
  classical
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, h]

/-- Task `0` has two immediate successors, so the order is not a set of chains. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec
    (bitEncode ((((2, 1, [2], [[1], [1], [1]], 3), [(0, 1), (0, 2)]), [0, 0, 0]) :
      TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)) = false :=
  malformed_rejected _ fun h => by
    have h₁ : ImmediatePredecessor
        ((2, 1, [2], [[1], [1], [1]], 3), [(0, 1), (0, 2)]) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      unfold ImmediatePredecessor Prec
      decide
    have h₂ : ImmediatePredecessor
        ((2, 1, [2], [[1], [1], [1]], 3), [(0, 1), (0, 2)]) ⟨0, by decide⟩ ⟨2, by decide⟩ := by
      unfold ImmediatePredecessor Prec
      decide
    exact absurd (h.2.2.2.2.2.1.1 _ _ _ h₁ h₂) (by decide)

/-- A size of `3` exceeds the two processors. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec
    (bitEncode ((((2, 1, [2], [[3]], 2), []), [0]) :
      TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)) = false :=
  malformed_rejected _ fun h => by
    have h0 := h.2.2.2.2.1 ⟨0, by decide⟩
    revert h0
    unfold req
    decide

/-- An instance needs at least one task. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec
    (bitEncode ((((2, 1, [2], [], 2), []), []) :
      TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)) = false :=
  malformed_rejected _ fun h => h.2.2.2.2.2.2.1 rfl

/-- Every task needs a release date. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec
    (bitEncode ((((2, 1, [2], [[1], [1]], 2), []), [0]) :
      TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)) = false :=
  malformed_rejected _ fun h => absurd h.2.2.2.2.2.2.2 (by decide)

example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec [] = false := by
  have hd : bitDecode (α := TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance) [] =
    none := rfl
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, hd]

example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode yesInst) = true :=
  yes_accepted

example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode fullInst) = false :=
  full_rejected

/-- The NP verifier accepts some short certificate for the feasible instance and rejects every
short certificate for the instance whose release date misses the deadline. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInst).length ∧
      R (bitEncode yesInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode lateInst).length →
      R (bitEncode lateInst, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := twoProcessorConcurrencyUnitChainsReleaseMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode lateInst, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [late_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanTwoProcessorConcurrencyUnitChainsReleaseMakespanMemNP
