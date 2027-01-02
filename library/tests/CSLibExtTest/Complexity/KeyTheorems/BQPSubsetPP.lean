/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.BQPSubsetPP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPP.Tests

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open MetaMathlibExt BitstringEncoding ComplexityTheory

private def lowBit (x : List Bool) := decide (qBit 0 (qNumOf x) = 1)

private theorem initial_probability (x : List Bool) (a : ℕ) :
    acceptProb (bqpInitState x a) = if lowBit x then 1 else 0 := by
  have he := pathPairGap_eq (gs := []) x a (by simp)
  simp only [pathPairGap, pathEnd, pathNum, List.length_nil, ↓reduceIte, star_one, mul_one,
    Fintype.sum_unique, List.map_nil, List.prod_nil, Nat.cast_one, one_pow, one_mul,
    applyCircuit, List.foldl_nil] at he
  by_cases hx : qBit 0 (qNumOf x) = 1 <;> simp [lowBit, hx, outSign, bqpInitIndex] at he ⊢ <;>
    linarith

private theorem constant_gates (gs : List QGate) : IsPolyTime (fun _ : List Bool => gs) :=
  PHCollapse.polyDecode (PHCollapse.polyConst (bitEncode gs))

-- With no gates or ancillas the circuit reads the low bit of its input, rejecting the empty word.
private theorem lowBit_in_BQP : lowBit ∈ BQP := by
  refine ⟨0, 0, _, constant_gates [], by simp, by simp, fun x => ?_⟩
  simp only [applyCircuit, List.foldl_nil, initial_probability]
  cases lowBit x <;> norm_num

-- One PP verifier must have a strict majority on [true] and no majority on the empty input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    2 * Set.ncard {r : Fin (p.eval 1) → Bool | R ([true], List.ofFn r) = true} >
      2 ^ (p.eval 1) ∧
    2 * Set.ncard {r : Fin (p.eval 0) → Bool | R ([], List.ofFn r) = true} ≤
      2 ^ (p.eval 0) := by
  obtain ⟨p, R, hR, h⟩ := bqp_subset_pp lowBit_in_BQP
  exact ⟨p, R, hR, (h [true]).1 (by decide), (h []).2 (by decide)⟩

-- With two ancillas, one Pauli X gate flips the same output bit, including on empty input.
example : (fun x => !(lowBit x)) ∈ PP := by
  apply bqp_subset_pp
  let g : QGate := (0, 1, xLowEntries)
  refine ⟨Polynomial.C 2, 1, _, constant_gates [g], by simp, ?_, fun x => ?_⟩
  · intro x gate hg
    obtain rfl : gate = g := List.mem_singleton.mp hg
    exact qGateWellFormed_onLow xGate xGate_unitary (by decide) (by rw [Polynomial.eval_C]; omega)
  · have hN : 2 ≤ x.length + (Polynomial.C 2).eval x.length := by rw [Polynomial.eval_C]; omega
    have he := acceptProb_applyGate_xLow hN (bqpInitState x _)
    rw [sqNorm_bqpInitState, initial_probability] at he
    simp only [applyCircuit, List.foldl_cons, List.foldl_nil, g, he]
    cases lowBit x <;> norm_num

end MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPP.Tests
