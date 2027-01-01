/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathSatDecPolyManyOneRedDirectedHamiltonianPath
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Directed Hamiltonian path decision examples

These examples cover a path, a well-formed graph with no path, a malformed
graph, and decoding failure.
-/

open MetaMathlibExt.Complexity.NPComplete.DirectedHamiltonianPath
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

example :
    ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
      directedHamiltonianPathDec (reduce (encodeCNF [[(0, true), (1, false)], [(1, true)]])) =
        true ∧
      directedHamiltonianPathDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      directedHamiltonianPathDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, heq⟩ := satDec_polyManyOneRed_directedHamiltonianPath
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← heq]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp
  · rw [← heq, Bool.eq_false_iff, ne_eq,
      Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have htrue := hv [(0, true)] (by simp)
    have hfalse := hv [(0, false)] (by simp)
    simp at htrue hfalse
    simp_all
  · rw [← heq, Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by rfl)]

example : directedHamiltonianPathDec
    (bitEncode (3, ([(0, 1), (1, 2)] : List (ℕ × ℕ)))) = true := by
  classical
  simp only [directedHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], 0, 2, [0, 1, 2], ?_⟩
  simp [Cslib.Complexity.Karp.IsHamPath, Cslib.Complexity.Path.arc]

example : directedHamiltonianPathDec
    (bitEncode (3, ([] : List (ℕ × ℕ)))) = false := by
  classical
  simp only [directedHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, _, _, p, hp⟩
  obtain ⟨_, hlen, _, _, _, hc⟩ := hp
  match p, hlen with
  | [a, b, c], _ =>
    simp [Cslib.Complexity.Path.arc] at hc

example : directedHamiltonianPathDec
    (bitEncode (3, ([(0, 1), (0, 1), (1, 2)] : List (ℕ × ℕ)))) = false := by
  classical
  simp only [directedHamiltonianPathDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, _⟩
  have hn := hw.2.1
  simp at hn

example : directedHamiltonianPathDec [] = false := by
  rfl
