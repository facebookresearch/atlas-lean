/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Quantum.OneWayPuzzle

/-! # Regression tests for one-way puzzles -/

namespace Cslib.OneWayPuzzleWanted

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

/-- The working qubits are the input bits and the ancillas. -/
example (A : QuantumProcedure α) (x : List Bool) :
    A.qubits x = x.length + A.ancillas.eval x.length := rfl

/-- The event that always holds has probability one. -/
example (A : QuantumProcedure α) (x : List Bool) : A.eventProb x (fun _ => true) = 1 := by
  unfold QuantumProcedure.eventProb
  simpa using A.sum_outcomeProb x

/-- The event that never holds has probability zero. -/
example (A : QuantumProcedure α) (x : List Bool) : A.eventProb x (fun _ => false) = 0 := by
  unfold QuantumProcedure.eventProb
  simp

/-- Event probabilities are nonnegative. -/
example (A : QuantumProcedure α) (x : List Bool) (event : α → Bool) :
    0 ≤ A.eventProb x event := by
  unfold QuantumProcedure.eventProb
  refine Finset.sum_nonneg fun y _ => ?_
  split
  · exact A.outcomeProb_nonneg x y
  · exact le_rfl

/-- With empty advice at `n = 0`, the framed empty puzzle has length `3`. -/
example (A : NonuniformAdversary) (h : A.advice 0 = []) : (A.input 0 []).length = 3 := by
  simp [NonuniformAdversary.input_length, h]

/-- With the same advice at `n` and `n + 1`, the framed input grows by `12`. -/
example (A : NonuniformAdversary) (n : ℕ) (s : List Bool) (h : A.advice (n + 1) = A.advice n) :
    (A.input (n + 1) s).length = (A.input n s).length + 12 := by
  rw [NonuniformAdversary.input_length, NonuniformAdversary.input_length, h]
  ring

/-- A classical-advice adversary viewed as a quantum-advice adversary has no advice qubits. -/
example (A : NonuniformAdversary) (n : ℕ) :
    (QuantumAdviceAdversary.ofNonuniform A).adviceQubits.eval n = 0 := by
  simp [QuantumAdviceAdversary.ofNonuniform]

/-- The event that always holds has probability one for a quantum-advice adversary. -/
example (A : QuantumAdviceAdversary) (n : ℕ) (s : List Bool) :
    A.eventProb n s (fun _ => true) = 1 := by
  unfold QuantumAdviceAdversary.eventProb
  simpa using A.sum_outcomeProb n s

/-- The event that never holds has probability zero for a quantum-advice adversary. -/
example (A : QuantumAdviceAdversary) (n : ℕ) (s : List Bool) :
    A.eventProb n s (fun _ => false) = 0 := by
  unfold QuantumAdviceAdversary.eventProb
  simp

/-- An empty advice register gives the classical-advice adversary's event probabilities. -/
example (A : NonuniformAdversary) (n : ℕ) (s : List Bool) (event : List Bool → Bool) :
    (QuantumAdviceAdversary.ofNonuniform A).eventProb n s event =
      A.procedure.eventProb (A.input n s) event :=
  QuantumAdviceAdversary.eventProb_ofNonuniform A n s event

/-- Quantum-advice security gives classical-advice security. -/
example (S : QuantumProcedure (List Bool × List Bool)) (V : List Bool → List Bool → Bool)
    (h : oneWayPuzzleQuantumAdvice S V) : oneWayPuzzle S V :=
  oneWayPuzzle_of_oneWayPuzzleQuantumAdvice h

/-- Quantum-advice security requires a computable verifier. -/
example (S : QuantumProcedure (List Bool × List Bool)) (V : List Bool → List Bool → Bool)
    (h : oneWayPuzzleQuantumAdvice S V) : Computable₂ V :=
  h.1
open Cslib.Complexity.Classes

private theorem qNumOf_lt_pow' (x : List Bool) : qNumOf x < 2 ^ x.length := by
  induction x with
  | nil => simp [qNumOf]
  | cons b x ih =>
    simp only [qNumOf, List.length_cons, pow_succ]
    split <;> omega

/-- The advice state sits on the ancillas right after the input: at the index of the input's basis
state with advice basis index `i` and zero above, the initial amplitude is the advice amplitude. -/
example (A : QuantumAdviceAdversary) (n : ℕ) (s : List Bool)
    (i : Fin (2 ^ A.adviceQubits.eval n)) :
    A.initState n s ⟨qNumOf (A.input n s) + 2 ^ (A.input n s).length * i.val, by
      have h1 := qNumOf_lt_pow' (A.input n s)
      have h2 : i.val < 2 ^ A.procedure.ancillas.eval (A.input n s).length :=
        lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (A.adviceQubits_le n s))
      show _ < 2 ^ ((A.input n s).length + A.procedure.ancillas.eval (A.input n s).length)
      rw [pow_add]
      have h3 : 2 ^ (A.input n s).length * i.val + 2 ^ (A.input n s).length ≤
          2 ^ (A.input n s).length * 2 ^ A.procedure.ancillas.eval (A.input n s).length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
      omega⟩ = A.adviceState n i := by
  have h1 := qNumOf_lt_pow' (A.input n s)
  have hpos : 0 < 2 ^ (A.input n s).length := by positivity
  have hmod : (qNumOf (A.input n s) + 2 ^ (A.input n s).length * i.val) % 2 ^ (A.input n s).length =
      qNumOf (A.input n s) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hdiv : (qNumOf (A.input n s) + 2 ^ (A.input n s).length * i.val) / 2 ^ (A.input n s).length =
      i.val := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1, zero_add]
  simp only [QuantumAdviceAdversary.initState, tensorProd, basisState, zeroState, hmod, hdiv,
    Fin.val_cast, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, ite_true, one_mul, mul_one]

end Cslib.OneWayPuzzleWanted
