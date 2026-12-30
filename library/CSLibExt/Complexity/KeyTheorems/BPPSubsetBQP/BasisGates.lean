/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# Writing a NAND into a fresh qubit

Use a CNOT for repeated operands and the exact five-gate Toffoli otherwise; then flip the target.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

namespace Nand

/-- The two- or six-gate circuit that toggles the target by the NAND of its controls. -/
def nandBlock (a b t : ℕ) : List QGate :=
  (if a = b then [controlledGate xGate a t] else toffoliGates a b t) ++ [embeddedGate xGate t a]

/-- Basis-index action of a NAND block: toggle the target unless both controls are one. -/
def writeNand (N a b t : ℕ) (s : Fin (2 ^ N)) : Fin (2 ^ N) :=
  if qBit a s.val = 1 ∧ qBit b s.val = 1 then s else flipBit N t s

/-- On a computational basis state the block performs the classical NAND-controlled flip with no
phase factor. -/
theorem nandBlock_single {a b t N : ℕ} (ha : a < t) (hb : b < t) (ht : t < N)
    (s : Fin (2 ^ N)) : applyCircuit N (nandBlock a b t) (Pi.single s 1) =
      Pi.single (writeNand N a b t s) 1 := by
  rw [nandBlock, applyCircuit_append]
  by_cases h : a = b
  · subst b
    simp only [ite_true]
    change applyGate N _ (applyGate N _ _) = _
    rw [applyGate_cnot_single ha.ne (ha.trans ht) ht, applyGate_embeddedGate_xGate_single
      ha.ne' ht (ha.trans ht)]
    by_cases h₁ : qBit a s.val = 1 <;> simp [writeNand, cnotIndex, h₁, flipBit_flipBit]
  · simp only [ite_eq_right h,
      applyCircuit_toffoliGates_single h ha.ne hb.ne (ha.trans ht) (hb.trans ht) ht]
    change applyGate N _ _ = _
    rw [applyGate_embeddedGate_xGate_single ha.ne' ht (ha.trans ht)]
    by_cases h₁ : qBit a s.val = 1 ∧ qBit b s.val = 1 <;>
      simp [writeNand, toffoliIndex, h₁, flipBit_flipBit]

/-- A block uses at most six well-formed gates when both sources precede an in-range target. -/
theorem nandBlock_budget {a b t N : ℕ} (ha : a < t) (hb : b < t) (ht : t < N) :
    (nandBlock a b t).length ≤ 6 ∧ ∀ g ∈ nandBlock a b t, QGateWellFormed N g := by
  constructor
  · unfold nandBlock
    split <;> simp [toffoliGates]
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · by_cases hab : a = b
      · simp only [hab, ite_true, List.mem_singleton] at h
        subst g
        exact controlledGate_wellFormed xGate xGate_unitary hb.ne (hb.trans ht) ht
      · rw [ite_eq_right hab] at h
        exact toffoliGates_wellFormed hab ha.ne hb.ne (ha.trans ht) (hb.trans ht) ht g h
    · obtain rfl := List.mem_singleton.mp h
      exact embeddedGate_wellFormed xGate xGate_unitary ha.ne' ht (ha.trans ht)

/-- The Boolean value of one bit of a basis index. -/
def readBit {N : ℕ} (i : ℕ) (s : Fin (2 ^ N)) : Bool := decide (qBit i s.val = 1)

/-- The NAND-controlled flip preserves every wire other than its target. -/
theorem read_write_other {N a b t j : ℕ} (hj : j ≠ t) (s : Fin (2 ^ N)) :
    readBit j (writeNand N a b t s) = readBit j s := by
  unfold writeNand
  split
  · rfl
  · simp only [readBit, qBit_flipBit_of_ne hj]

/-- On a clean target the NAND-controlled flip writes the Boolean NAND of the two source bits. -/
theorem read_write_new {N a b t : ℕ} (ht : t < N) (s : Fin (2 ^ N)) (hz : readBit t s = false) :
    readBit t (writeNand N a b t s) = !(readBit a s && readBit b s) := by
  have h₀ : qBit t s.val = 0 := by
    unfold readBit at hz
    have hn := of_decide_eq_false hz
    exact Fin.ext (by have := (qBit t s.val).isLt; omega)
  by_cases ha : qBit a s.val = 1 <;> by_cases hb : qBit b s.val = 1 <;>
    simp [readBit, writeNand, ha, hb, h₀, qBit_flipBit_self ht]

end Nand

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
