/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reductions to HAMILTONIAN CYCLE (UNDIRECTED) -/

open Cslib.CookLevin Cslib.Complexity MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

example : NPHard hamiltonianCycleUndirectedDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_hamiltonianCycleUndirected

-- A single edge is no cycle: a genuine cycle needs three vertices.
example : hamiltonianCycleUndirectedDec
    (bitEncode ((2, [(0, 1)]) : HamiltonianCycleUndirectedInstance)) = false := by
  simp [hamiltonianCycleUndirectedDec, HamiltonianCycleUndirectedFeasible]

-- The same map sends the one-vertex path instance to a yes-instance, the two-vertex edge to a
-- yes-instance, three isolated vertices and a string that encodes no instance to no-instances.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    hamiltonianCycleUndirectedDec
      (f (bitEncode ((1, []) : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance))) =
        true ∧
    hamiltonianCycleUndirectedDec (f (bitEncode
      ((2, [(0, 1)]) : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance))) = true ∧
    hamiltonianCycleUndirectedDec
      (f (bitEncode ((3, []) : HamiltonianPathUndirected.HamiltonianPathUndirectedInstance))) =
        false ∧
    hamiltonianCycleUndirectedDec (f []) = false := by
  obtain ⟨f, hf, hfx⟩ := hamiltonianPathUndirected_polyManyOneRed_hamiltonianCycleUndirected
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← hfx]
    simp only [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, [0], by simp, rfl,
      fun v => by simp [Subsingleton.elim v 0], fun j hj => by simp at hj⟩
  · rw [← hfx]
    simp only [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, [0, 1], by decide, rfl,
      fun v => by fin_cases v <;> simp, fun j hj => ?_⟩
    have : j = 0 := by simp at hj; omega
    subst this
    simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph]
  · rw [← hfx]
    simp only [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, bitDecode_bitEncode,
      decide_eq_false_iff_not, not_and]
    rintro - ⟨p, -, hl, -, ha⟩
    have h := ha 0 (by rw [hl]; decide)
    simp [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  · rw [← hfx]
    have h : bitDecode (α := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance) [] =
      none := rfl
    simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, h]
