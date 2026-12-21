/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.CircuitLowerBoundFrequency
import Cslib.Computability.Circuit.Boolean.Basic

open Cslib.Circuits Cslib.Complexity.BooleanFunctions

private def constCircuit (b : Bool) (n : ℕ) : Circuit Boolean.signature n 1 :=
  ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

private theorem eval_const (b : Bool) (n : ℕ) (x : Fin n → Bool) :
    (constCircuit b n).eval Boolean.interpretation x 0 = b := rfl

private def gateSize {n : ℕ} (c : Circuit Boolean.signature n 1) : ℕ := c.size

private def oddLength (w : List Bool) : Bool := decide (w.length % 2 = 1)

-- The all-false family fails on odd lengths, independently of the input bits.
example : InfinitelyOftenCircuitHard Boolean.interpretation {constCircuit false} gateSize
    (fun _ => 1) oddLength := by
  apply infinitelyOftenCircuitHard_iff.mpr
  intro C hC _ N
  obtain rfl := Set.mem_singleton_iff.mp hC
  refine ⟨2 * N + 1, by omega, fun _ => false, ?_⟩
  have h : (2 * N + 1) % 2 = 1 := by omega
  simp [eval_const, oddLength, h]

-- At the arbitrarily large even lengths the same family computes the language.
example : ¬ AlmostEverywhereCircuitHard Boolean.interpretation {constCircuit false} gateSize
    (fun _ => 1) oddLength := by
  intro h
  obtain ⟨N, hN⟩ := almostEverywhereCircuitHard_iff.mp h _ (Set.mem_singleton _) (fun _ => le_rfl)
  obtain ⟨x, hx⟩ := hN (2 * N) (by omega)
  exact hx (by simp [eval_const, oddLength])

private def alternating (b : Bool) (n : ℕ) : Circuit Boolean.signature n 1 :=
  constCircuit (if n % 2 = 0 then b else !b) n

-- Neither family computes the constant-false language eventually, although one of the two
-- computes it at every length. This distinguishes the order of the family and length quantifiers.
example : InfinitelyOftenCircuitHard Boolean.interpretation {alternating false, alternating true}
    gateSize (fun _ => 1) (fun _ => false) := by
  apply infinitelyOftenCircuitHard_iff.mpr
  intro C hC _ N
  have he : (2 * N) % 2 = 0 := by omega
  rcases Set.mem_insert_iff.mp hC with rfl | hC
  · exact ⟨2 * N + 1, by omega, fun _ => false, by simp [alternating, eval_const]⟩
  · obtain rfl := Set.mem_singleton_iff.mp hC
    exact ⟨2 * N, by omega, fun _ => false, by simp [alternating, eval_const, he]⟩

example (n : ℕ) : ∃ C ∈ ({alternating false, alternating true} : Set _),
    gateSize (C n) ≤ 1 ∧ ∀ x, (C n).eval Boolean.interpretation x 0 = false := by
  by_cases h : n % 2 = 0
  · exact ⟨alternating false, by simp, le_rfl, fun x => by simp [alternating, eval_const, h]⟩
  · exact ⟨alternating true, by simp, le_rfl, fun x => by simp [alternating, eval_const, h]⟩

-- Zero budget excludes the one-gate family, even though it would compute the language.
example : AlmostEverywhereCircuitHard Boolean.interpretation {constCircuit false} gateSize
    (fun _ => 0) (fun _ => false) := by
  apply almostEverywhereCircuitHard_iff.mpr
  intro C hC hsize
  obtain rfl := Set.mem_singleton_iff.mp hC
  have hs : 1 ≤ 0 := hsize 0
  omega

-- With enough gates, the all-true family fails everywhere on the constant-false language.
example : InfinitelyOftenCircuitHard Boolean.interpretation {constCircuit true} gateSize
    (fun _ => 1) (fun _ => false) := by
  apply AlmostEverywhereCircuitHard.infinitelyOften
  apply almostEverywhereCircuitHard_iff.mpr
  intro C hC _
  obtain rfl := Set.mem_singleton_iff.mp hC
  exact ⟨0, fun _ _ => ⟨fun _ => false, by simp [eval_const]⟩⟩
