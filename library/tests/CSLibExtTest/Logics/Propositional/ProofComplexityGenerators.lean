/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.ProofComplexityGenerators

/-!
# Tests for proof complexity generators

These examples build the generator `x ↦ x 0` that appends a zero bit, computed by circuits with
one constant gate, and check its τ-formulas: `τ(g)_b` is a tautology when the last bit of `b` is
one and not a tautology when `b` is an output, so it lies in the set of τ-formulas of the
generator exactly in the first case. They also check that appending a bit misses strings of every
length, so the complement of its range is infinite.
-/

@[expose] public section

namespace CSLibExtTest.Logics.Propositional.ProofComplexityGenerators

open Cslib.Circuits Cslib.Complexity.ProofComplexityGenerators

/-- The circuit with `n` inputs and `n + 1` outputs that copies its inputs and appends the
constant `0`, using one gate. -/
def padCircuit (n : ℕ) : Circuit Boolean.signature n (n + 1) where
  program := Program.empty.gate ⟨.const false, Fin.elim0⟩
  outputs := Fin.lastCases (Wire.gate 0) fun i => Wire.input i

theorem padCircuit_eval_castSucc (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (padCircuit n).eval Boolean.interpretation x i.castSucc = x i := by
  simp [padCircuit, Circuit.eval, Program.trace]

theorem padCircuit_eval_last (n : ℕ) (x : Fin n → Bool) :
    (padCircuit n).eval Boolean.interpretation x (Fin.last n) = false := by
  simp [padCircuit, Circuit.eval, Program.trace, Program.eval, Line.eval, Boolean.interpretation]
  rfl

/-- The generator `x ↦ x 0`, which appends a zero bit to every input. -/
def padGenerator : Generator where
  toFun x := x ++ [false]
  outputLength n := n + 1
  lt_outputLength n := Nat.lt_succ_self n
  circuit := padCircuit
  size_le := ⟨1, fun n => by simp [padCircuit]⟩
  toFun_ofFn n x := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [padCircuit_eval_castSucc, padCircuit_eval_last]

/-- The string of `n + 1` ones is not an output of the padding circuit, so its τ-formula is a
tautology and belongs to the τ-formulas of the generator. -/
example (n : ℕ) (hn : 1 ≤ n) : tauFormula (padCircuit n) (fun _ => true) ∈ padGenerator.tauFormulas
    := by
  refine ⟨n, hn, fun _ => true, ?_, rfl⟩
  rintro ⟨x, hx⟩
  have := congrFun hx (Fin.last n)
  simp [padGenerator, padCircuit_eval_last] at this

example (n : ℕ) : IsTautology (tauFormula (padCircuit n) (fun _ => true)) := by
  rw [isTautology_tauFormula_iff]
  rintro ⟨x, hx⟩
  have := congrFun hx (Fin.last n)
  rw [padCircuit_eval_last] at this
  exact Bool.false_ne_true this

/-- Every output of the padding circuit, here the output `1 0` on the input `1`, gives a
τ-formula that is not a tautology. -/
example : ¬ IsTautology
    (tauFormula (padCircuit 1) (Fin.lastCases false fun _ => true : Fin 2 → Bool)) := by
  rw [isTautology_tauFormula_iff, not_not]
  refine ⟨fun _ => true, ?_⟩
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [padCircuit_eval_last, Fin.lastCases_last]
  · rw [padCircuit_eval_castSucc, Fin.lastCases_castSucc]

/-- Appending a bit leaves infinitely many strings outside the range. -/
example : (Set.range fun x : List Bool => x ++ [false])ᶜ.Infinite :=
  infinite_compl_range_of_length_eq fun x => by simp

end CSLibExtTest.Logics.Propositional.ProofComplexityGenerators
