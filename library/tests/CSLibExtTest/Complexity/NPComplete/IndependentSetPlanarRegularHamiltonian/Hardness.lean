/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Hardness
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Ports
import CSLibExt.Computability.Complexity.DenseToBinary

/-! Tests of the reduction on raw inputs and of the two tour layouts. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

-- In either degree the same polynomial-time function must handle the three inputs:
-- no clauses, one empty clause, and an incomplete header.
example (k : ℕ) (hk : k = 4 ∨ k = 5) :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      independentSetPlanarRegularHamiltonianDec k (f (encodeCNF [])) = true ∧
      independentSetPlanarRegularHamiltonianDec k (f (encodeCNF [[]])) = false ∧
      independentSetPlanarRegularHamiltonianDec k (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_independentSetPlanarRegularHamiltonian k hk
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ ↦ false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    have impossible := (satDec_encodeCNF [[]]).mp hs
    simp [CNFSat] at impossible
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- Three alternate steps, each with a gain of two. The old step is still present.
example (B : Piece false) (es : List (ℕ × ℕ)) (h : (0, 1) ∈ es) :
    let x := expand B (6, es, 2)
    x.1 = 24 ∧ x.2.2 = 8 ∧ (0, 7) ∈ x.2.1 := by
  refine ⟨rfl, by simp [expand, count, gain], List.mem_dedup.mpr ?_⟩
  refine List.mem_map.mpr ⟨(0, 7), ?_, rfl⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(0, 1), h, rfl⟩)

-- The last two-copy block ends at the original vertex zero. Its closing edge is reversed
-- when oriented for the output list.
example (B : Piece true) (es : List (ℕ × ℕ)) :
    let x := expand B (6, es, 2)
    x.1 = 150 ∧ x.2.2 = 44 ∧ (0, 149) ∈ x.2.1 := by
  refine ⟨rfl, rfl, List.mem_dedup.mpr (List.mem_map.mpr ⟨(0, 149), ?_, rfl⟩)⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨5, List.mem_range.mpr (show 5 < 6 by decide), List.mem_cons.mpr (.inr
      (List.mem_cons.mpr (.inl rfl)))⟩)

-- A large binary count paired with an empty edge list does not trigger a long loop.
example (d : Bool) (B : Piece d) (n K : ℕ) : (capped B (n, [], K)).2.1 = [] := by
  simp [capped]
