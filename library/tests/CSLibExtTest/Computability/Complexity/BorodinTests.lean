/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Borodin
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CSLibExtTest.Borodin

open Cslib.BorodinWanted Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open Cslib.Turing.MultiTapeTM MetaMathlibExt.BitstringEncoding

-- The two inclusions, for one space bound.
example {s : ℕ → ℕ} (hs : IsSpaceConstructible s) (hlog : ∀ n, Nat.log 2 (n + 1) ≤ s n) :
    UniformSpaceDepth s s ⊆ DSPACE s ∧ NSPACE s ⊆ UniformSpaceDepth s fun n => s n ^ 2 :=
  borodin.1 s hs hlog

-- The polynomial corollary, for one decision problem.
example (L : DecisionProblem) :
    (langOf L, (langOf L)ᶜ) ∈ NCPoly ↔ L ∈ Cslib.Complexity.Classes.PSPACE := borodin.2 L

/- A space bound to which the inclusions apply. -/
private theorem isSpaceConstructible_sq : IsSpaceConstructible fun n => (n + 1) ^ 2 :=
  Cslib.Complexity.SpaceBoundedCircuits.exists_power_machine 2

private theorem log_le_sq (n : ℕ) : Nat.log 2 (n + 1) ≤ (n + 1) ^ 2 :=
  (Nat.log_le_self 2 (n + 1)).trans (Nat.le_self_pow two_ne_zero _)

example : NSPACE (fun n => (n + 1) ^ 2) ⊆
    UniformSpaceDepth (fun n => (n + 1) ^ 2) fun n => ((n + 1) ^ 2) ^ 2 :=
  (borodin.1 _ isSpaceConstructible_sq log_le_sq).2

-- Savitch's theorem, with the real logarithm in the hypothesis.
example {s : ℕ → ℕ} (hs : IsSpaceConstructible s)
    (hlog : ∀ n : ℕ, 1 ≤ n → Real.logb 2 n ≤ s n) : NSPACE s ⊆ DSPACE fun n => s n ^ 2 :=
  Cslib.Complexity.Savitch.NSPACE_subset_DSPACE_sq hs fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.cast_le.mp ((Real.natLog_le_logb n 2).trans (by exact_mod_cast hlog n hn))

example : NSPACE (fun n => (n + 1) ^ 2) ⊆ DSPACE fun n => ((n + 1) ^ 2) ^ 2 :=
  Cslib.Complexity.Savitch.NSPACE_subset_DSPACE_sq isSpaceConstructible_sq fun n =>
    (Nat.log_mono_right n.le_succ).trans (log_le_sq n)

/- A machine without work tapes that writes a fixed word on every input. -/
private theorem exists_writer (w : List Bool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      ∀ x, tm.Computes x w ∧ tm.RunsInSpace x 0 := by
  obtain ⟨k, State, hfin, tm, h⟩ := StackProgram.exists_machine (K := Fin 0)
    (StackProgram.emitW w) ()
  exact ⟨k, State, hfin, tm, fun x => by
    simpa [StackProgram.Store.init] using h x 0 _ (StackProgram.exec_emitW w fun q => q.elim0)⟩

/- The circuits with one constant gate for each input length. -/
private theorem const_mem (b : Bool) : {_x : List Bool | b = true} ∈
    UniformSpaceDepth (fun n => (n + 1) ^ 2) fun n => (n + 1) ^ 2 := by
  obtain ⟨k₁, Q₁, h₁, tm₁, H₁⟩ := exists_writer (bitEncode 1)
  obtain ⟨k₂, Q₂, h₂, tm₂, H₂⟩ := exists_writer (bitEncode (acGateToPair (.const b : ACGate 0)))
  refine ⟨0, 0, 1, 1, fun _ => [.const b], ⟨⟨0, 0, k₁, Q₁, h₁, tm₁, fun n => ?_⟩,
    ⟨0, 0, k₂, Q₂, h₂, tm₂, fun n j hj => ?_⟩⟩, fun n => ⟨?_, ?_, ?_, ?_, ?_, fun x _ => ?_⟩⟩
  · simpa using H₁ _
  · obtain rfl : j = 0 := by simpa using hj
    simpa [acGateToPair] using H₂ _
  · intro j hj r hr
    obtain rfl : j = 0 := by simpa using hj
    simp [gateInputs] at hr
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    trivial
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    trivial
  · simp
  · simp [circuitDepth, circuitDepths, gateDepthOf]
  · simp [circuitEval, gateValue]

-- Uniform circuits accept as well as reject, and their languages are in deterministic space.
example : (Set.univ : Set (List Bool)) ∈ DSPACE fun n => (n + 1) ^ 2 := by
  simpa using (borodin.1 _ isSpaceConstructible_sq log_le_sq).1 (const_mem true)

example : (∅ : Set (List Bool)) ∈ DSPACE fun n => (n + 1) ^ 2 := by
  simpa using (borodin.1 _ isSpaceConstructible_sq log_le_sq).1 (const_mem false)

section Reachability

open Cslib.Complexity.ReachabilityCircuit Cslib.Complexity.CircuitGenerator

/- The first gate of the tree for the words `[true]` and `[false]` tells whether `[true]` is reached
from `[false]` in two steps, here for the relations with and without the step from `[false]`. -/
private def verdict (e : List Bool → List Bool → Bool) : Bool :=
  (circuitEval (circuit 0 1 (fun u v => .const (e u v)) (numGates 1)) Fin.elim0).getLast? =
    some true

example : verdict (fun _ v => v == [true]) = true := by decide +kernel
example : verdict (fun u v => u == [true] && v == [true]) = false := by decide +kernel

end Reachability

#print axioms borodin
#print axioms Cslib.Complexity.Savitch.NSPACE_subset_DSPACE_sq

end CSLibExtTest.Borodin
