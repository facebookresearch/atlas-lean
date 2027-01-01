/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CatalyticLogspaceClpSubsetCzplp

namespace CSLibExtTest.TheoryOfComputation.CatalyticLogspaceClpSubsetCzplp

open Cslib.Complexity.Catalytic Cslib.CatalyticLogspaceWanted _root_.Turing

-- With `czplp_subset_czpl`, every problem in CLP lies in CZPL.
example : CLP ⊆ CZPL := fun _ hL ↦ czplp_subset_czpl (clp_subset_czplp hL)

-- With `clp_subset_cl`, every problem in CLP lies both in CL and in CZPLP.
example : CLP ⊆ CL ∩ CZPLP := fun _ hL ↦ ⟨clp_subset_cl hL, clp_subset_czplp hL⟩

/-- The decision problem asking whether the first input bit is `true`; the empty input is
rejected. -/
def firstBit (x : List Bool) : Bool := x.head? == some true

/-- A machine with only the catalytic tape that, in its single step, outputs whether the symbol
under the input head is `true`, and halts. -/
def firstBitTM : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ a _ ↦ ⟨0, fun _ ↦ (none, 0), some (a == some true), none⟩

/-- At the start, the input head reads the first input bit, or a blank on the empty input. -/
lemma inputSymbol_catalyticStart (x τ : List Bool) :
    (catalyticStart (k := 0) () x τ).inputSymbol = x.head? := by
  cases x with
  | nil => exact inputSymbol_eq_none_of_boundary (Or.inr rfl)
  | cons a xs => exact inputSymbolInner 0 (by simp) (by simp)

/-- The single step of `firstBitTM` halts with the answer on the output tape, leaving `workTapes` and `workTapePos` unchanged. -/
lemma step_catalyticStart (x τ : List Bool) :
    firstBitTM.step (catalyticStart firstBitTM.q₀ x τ) =
      ⟨none, 1, (catalyticStart (k := 0) () x τ).workTapes,
        (catalyticStart (k := 0) () x τ).workTapePos, [firstBit x]⟩ := by
  rw [MultiTapeTM.step_of_state rfl, firstBitTM, MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl (by simp [moveInputPos_zero]) rfl (funext fun _ ↦ by simp) ?_
  simp [inputSymbol_catalyticStart, firstBit]

/-- After any number of steps, `firstBitTM` leaves `workTapes` and `workTapePos` unchanged. -/
lemma runFrom_catalyticStart_tapes (x τ : List Bool) (j : ℕ) :
    (firstBitTM.runFrom (catalyticStart firstBitTM.q₀ x τ) j).workTapes =
        (catalyticStart (k := 0) () x τ).workTapes ∧
      (firstBitTM.runFrom (catalyticStart firstBitTM.q₀ x τ) j).workTapePos =
        (catalyticStart (k := 0) () x τ).workTapePos := by
  cases j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j =>
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (Nat.succ_le_succ (Nat.zero_le j))
      (by rw [MultiTapeTM.runFrom, Function.iterate_one, step_catalyticStart])]
    rw [MultiTapeTM.runFrom, Function.iterate_one, step_catalyticStart]
    exact ⟨rfl, rfl⟩

/-- `firstBitTM` decides `firstBit` in polynomial-time catalytic logspace, with work space
$\lfloor \log_2 (n + 1) \rfloor + 1$, catalytic space $n$ and one step. -/
theorem firstBit_mem_clp : firstBit ∈ CLP := by
  refine ⟨1, 1, 0, Unit, inferInstance, firstBitTM, fun x τ ↦ ⟨1, ?_⟩, fun x τ ↦ ?_⟩
  · have hstep := step_catalyticStart x (List.ofFn τ)
    have hone : firstBitTM.runFrom (catalyticStart firstBitTM.q₀ x (List.ofFn τ)) 1 =
        firstBitTM.step (catalyticStart firstBitTM.q₀ x (List.ofFn τ)) := rfl
    refine ⟨by rw [hone, hstep], by rw [hone, hstep], by rw [hone, hstep]; rfl,
      fun _ _ ↦ by simp, fun j ↦ ?_⟩
    obtain ⟨htapes, hpos⟩ := runFrom_catalyticStart_tapes x (List.ofFn τ) j
    refine ⟨⟨List.ofFn τ, by simp, by rw [htapes]; rfl⟩, ?_, ?_⟩ <;> rw [hpos] <;> simp
  · simp only [Polynomial.eval_one]
    rw [MultiTapeTM.runFrom, Function.iterate_one, step_catalyticStart]

-- Hence `firstBit`, which depends on the input, is decided with zero error in polynomial-time
-- catalytic logspace, with no randomized machine built by hand.
example : firstBit ∈ CZPLP := clp_subset_czplp firstBit_mem_clp

-- And so the answer on `[true]` differs from the answer on `[false]` for a problem in CZPLP.
example : ∃ L ∈ CZPLP, L [true] = true ∧ L [false] = false :=
  ⟨firstBit, clp_subset_czplp firstBit_mem_clp, rfl, rfl⟩

end CSLibExtTest.TheoryOfComputation.CatalyticLogspaceClpSubsetCzplp
