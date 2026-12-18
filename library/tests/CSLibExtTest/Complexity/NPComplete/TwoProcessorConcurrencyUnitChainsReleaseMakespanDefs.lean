/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan

open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed Prec)
open ResourceConstrainedSchedulingChainsUnitResource (IsChains)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance) :
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible i := by
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance

/-- If every task starts at or after its release date and ends by the deadline, the precedence
pairs are respected, and the limits hold at each time before the deadline, the schedule is
feasible. -/
private theorem feasible_of (i : Inst) (σ : Task i.1.1 → ℕ) (hr : ∀ t, releaseDate i t ≤ σ t)
    (hD : ∀ t, σ t + 1 ≤ i.1.1.2.2.2.2) (hprec : ∀ t t', Prec i.1 t t' → σ t + 1 ≤ σ t')
    (hsmall : ∀ u < i.1.1.2.2.2.2, (running i.1.1 σ u).card ≤ i.1.1.1 ∧
      ∀ k < i.1.1.2.1, ∑ t ∈ running i.1.1 σ u, req i.1.1 t k ≤ bound i.1.1 k) :
    TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible i := by
  have hempty : ∀ u, ¬ u < i.1.1.2.2.2.2 → running i.1.1 σ u = ∅ := fun u hu =>
    Finset.filter_eq_empty_iff.2 fun t _ h => by have := hD t; omega
  refine ⟨σ, hr, hD, fun u => ?_, hprec, fun u k hk => ?_⟩
  · by_cases hu : u < i.1.1.2.2.2.2
    · exact (hsmall u hu).1
    · simp [hempty u hu]
  · by_cases hu : u < i.1.1.2.2.2.2
    · exact (hsmall u hu).2 k hk
    · simp [hempty u hu]

/-- The parent part with no precedence pairs is well formed with a partial order. -/
private theorem prec_wf (i : PrecedenceResourceSchedulingInstance) (h : i.2 = [])
    (hw : ResourceConstrainedScheduling.WellFormed i.1) : PrecedenceWellFormed i :=
  ⟨hw, by simp [h], { irrefl := by unfold Prec; simp [h], trans := by unfold Prec; simp [h] }⟩

/-- With no precedence pairs the order is a set of chains. -/
private theorem chains_nil (i : PrecedenceResourceSchedulingInstance) (h : i.2 = []) :
    IsChains i := by
  unfold IsChains ResourceConstrainedSchedulingForestPrecedence.ImmediatePredecessor Prec
  simp [h]

/-- Two tasks of size `1`, two processors, bound `2`, deadline `1`, both released at `0`. -/
private abbrev yes : Inst := (((2, 1, [2], [[1], [1]], 1), []), [0, 0])

/-- Tasks of sizes `2` and `1`, otherwise the same. -/
private abbrev no : Inst := (((2, 1, [2], [[2], [1]], 1), []), [0, 0])

/-- One task of size `1` released at `1`, deadline `1`. -/
private abbrev late : Inst := (((2, 1, [2], [[1]], 1), []), [1])

/-- Both tasks at time `0`: sizes add up to the bound `2`. -/
private theorem yes_feasible : TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible yes :=
  feasible_of _ (fun _ => 0) (by decide) (by decide) (by unfold Prec; decide) (by decide)

/-- `yes` is well formed: sizes `1`, one release date per task. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨prec_wf _ rfl (by unfold ResourceConstrainedScheduling.WellFormed; decide), rfl, rfl, rfl,
    by decide, chains_nil _ rfl, by decide, rfl⟩

/-- The decision problem accepts `yes`. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode yes) = true := by
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode, yes_wellFormed,
      yes_feasible]

/-- With deadline `1` both tasks run at time `0`, with total size `3` above the bound `2`. -/
private theorem no_infeasible : ¬ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible no := by
  rintro ⟨σ, -, hD, -, -, hres⟩
  have h := hres 0 0 (by decide)
  have : running no.1.1 σ 0 = Finset.univ := by
    ext t
    have := hD t
    simp only [ResourceConstrainedScheduling.running, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hd : no.1.1.2.2.2.2 = 1 := rfl
    omega
  rw [this] at h
  revert h
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode no) = false := by
  refine ⟨⟨prec_wf _ rfl (by unfold ResourceConstrainedScheduling.WellFormed; decide), rfl, rfl,
    rfl, by decide, chains_nil _ rfl, by decide, rfl⟩, ?_⟩
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode, no_infeasible]

/-- A task released at `1` cannot finish by the deadline `1`: the well-formed `late` is
rejected. -/
example : WellFormed late ∧
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec (bitEncode late) = false := by
  have hf : ¬ TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible late := by
    rintro ⟨σ, hr, hD, -⟩
    have h1 := hr 0
    have h2 := hD 0
    have e : releaseDate late 0 = 1 := rfl
    have hd : late.1.1.2.2.2.2 = 1 := rfl
    omega
  refine ⟨⟨prec_wf _ rfl (by unfold ResourceConstrainedScheduling.WellFormed; decide), rfl, rfl,
    rfl, by decide, chains_nil _ rfl, by decide, rfl⟩, ?_⟩
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, bitDecode_bitEncode, hf]

/-- One task of size `1` and no release dates. -/
private abbrev noRel : Inst := (((2, 1, [2], [[1]], 1), []), [])

/-- One task of size `0` released at `0`. -/
private abbrev zeroSize : Inst := (((2, 1, [2], [[0]], 1), []), [0])

/-- No tasks. -/
private abbrev empty : Inst := (((2, 1, [2], [], 1), []), [])

/-- A missing release date reads as `0`, so the instance is feasible, but one release date per
task is required. -/
example : releaseDate noRel 0 = 0 ∧
    TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible noRel ∧
    ¬ WellFormed noRel :=
  ⟨rfl, feasible_of _ (fun _ => 0) (by decide) (by decide) (by unfold Prec; decide) (by decide),
    fun h => absurd h.2.2.2.2.2.2.2 (by decide)⟩

/-- A task of size `0` is malformed, although it fits anywhere. -/
example : TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible zeroSize ∧
    ¬ WellFormed zeroSize :=
  ⟨feasible_of _ (fun _ => 0) (by decide) (by decide) (by unfold Prec; decide) (by decide),
    fun h => absurd (h.2.2.2.2.1 0) (by decide)⟩

/-- An instance without tasks is malformed, although the empty schedule is feasible. -/
example : TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible empty ∧
    ¬ WellFormed empty :=
  ⟨feasible_of _ (fun t => t.elim0) (fun t => t.elim0) (fun t => t.elim0)
      (fun t => t.elim0) (by decide), fun h => absurd h.2.2.2.2.2.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorConcurrencyUnitChainsReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [twoProcessorConcurrencyUnitChainsReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan
