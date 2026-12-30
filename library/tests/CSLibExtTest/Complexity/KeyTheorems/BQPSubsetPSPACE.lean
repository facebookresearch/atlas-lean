/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.BQPSubsetPSPACE
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap

/-!
# Tests for BQP in PSPACE

The circuit with a single NOT gate on the output qubit accepts exactly the strings that do not
start with a true bit. The polynomial-space machine for this language must accept the empty string
and a string that starts with a false bit, and reject one that starts with a true bit.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPSPACE.Tests

open Turing Cslib.Complexity.Classes QuantumGates

private def notFirst (x : List Bool) : Bool := !x.headD false

private theorem acceptProb_init (x : List Bool) (a : ℕ) :
    acceptProb (bqpInitState x a) = if x.headD false then 1 else 0 := by
  have h (s : Fin (2 ^ (x.length + a))) :
      bqpInitState x a s = if s = bqpInitIndex x a then 1 else 0 := by
    have hx : qNumOf x < 2 ^ x.length := qNumOf_lt_two_pow_add x 0
    by_cases hs : s.val < 2 ^ x.length
    · simp [bqpInitState, tensorProd, basisState, zeroState, bqpInitIndex, Fin.ext_iff,
        Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]
    · have h₀ : s ≠ bqpInitIndex x a := by rintro rfl; exact hs hx
      simp [bqpInitState, tensorProd, zeroState, h₀, Nat.div_eq_zero_iff, hs]
  simp only [acceptProb, h]
  rw [Finset.sum_eq_single (bqpInitIndex x a) (fun s _ hs => by simp [hs]) (by simp)]
  cases x with
  | nil => simp [bqpInitIndex, qNumOf, qBit]
  | cons b x => cases b <;> simp [bqpInitIndex, qNumOf, qBit]

private theorem notFirst_mem : notFirst ∈ BQP := by
  refine ⟨.C 2, .C 1, fun _ => [(0, 1, xLowEntries)], ComplexityTheory.PolyTime.const _,
    fun x => by simp, ?_, fun x => ?_⟩
  · rintro x g hg
    obtain rfl := List.mem_singleton.mp hg
    exact qGateWellFormed_onLow xGate xGate_unitary (by norm_num) (by simp; omega)
  · have h := acceptProb_applyGate_xLow (N := x.length + (Polynomial.C 2).eval x.length) (by simp)
      (bqpInitState x _)
    rw [sqNorm_bqpInitState, acceptProb_init] at h
    change (_ → _ ≤ acceptProb (applyGate _ (0, 1, xLowEntries) _)) ∧
      (_ → acceptProb (applyGate _ (0, 1, xLowEntries) _) ≤ _)
    rw [h]
    unfold notFirst
    cases x.headD false <;> norm_num

example : ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S),
    tm.Computes [] [true] ∧ tm.Computes [false, true] [true] ∧
      tm.Computes [true, false] [false] := by
  obtain ⟨_, h⟩ := Set.mem_iUnion.mp (bqp_subset_pspace notFirst_mem)
  obtain ⟨_, _, k, S, hS, tm, hd, _⟩ := Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp h
  have hL (x : List Bool) : tm.Computes x [notFirst x] := by
    convert hd x using 2
    by_cases hx : notFirst x = true <;> simp [MultiTapeTM.indicator, langOf, hx]
  exact ⟨k, S, hS, tm, hL [], hL [false, true], hL [true, false]⟩

end MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPSPACE.Tests
