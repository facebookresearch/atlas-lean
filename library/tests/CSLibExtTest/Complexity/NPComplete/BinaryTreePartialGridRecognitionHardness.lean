/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionHardness

/-! # Tests for the reduction from SAT to BINARY TREE ∩ PARTIAL GRID RECOGNITION -/

namespace CSLibExtTest.Complexity.NPComplete.BinaryTreePartialGridRecognitionHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.BinaryTreePartialGridRecognition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    binaryTreePartialGridRecognitionDec :=
  satDec_polyManyOneRed_binaryTreePartialGridRecognition

-- The answer on the tree of a formula, given by its dense encoding.
private theorem dec_iff (φ : CNF) :
    binaryTreePartialGridRecognitionDec (bitEncode (treeInst (listOf (encodeCNF φ)))) = true ↔
      ∃ a, cnfSat φ a := by
  have h : SAT (encodeCNF φ) ↔ ∃ a, cnfSat φ a := by rw [SAT, decodeCNF_encodeCNF]
  rw [dec_treeInst, ← h]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

-- The empty formula gives a yes-instance.
example : binaryTreePartialGridRecognitionDec
    (bitEncode (treeInst (listOf (encodeCNF [])))) = true :=
  (dec_iff []).mpr ⟨[], by simp [cnfSat]⟩

-- A formula with an empty clause gives a no-instance.
example : binaryTreePartialGridRecognitionDec
    (bitEncode (treeInst (listOf (encodeCNF [[]])))) = false := by
  rw [← Bool.not_eq_true, dec_iff]
  rintro ⟨a, h⟩
  obtain ⟨j, b, hj, -⟩ := h [] (by simp)
  simp at hj

-- The formula `x₁ ∧ ¬x₀`, in which the slot `0` of the first clause is empty, gives a yes-instance.
example : binaryTreePartialGridRecognitionDec
    (bitEncode (treeInst (listOf (encodeCNF [[none, some true], [some false]])))) = true := by
  refine (dec_iff _).mpr ⟨[false, true], fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨1, true, rfl, rfl⟩
  · exact ⟨0, false, rfl, rfl⟩

-- The formula `x₀ ∧ ¬x₀` gives a no-instance.
example : binaryTreePartialGridRecognitionDec
    (bitEncode (treeInst (listOf (encodeCNF [[some true], [some false]])))) = false := by
  rw [← Bool.not_eq_true, dec_iff]
  rintro ⟨a, h⟩
  obtain ⟨j, b, hj, ha⟩ := h [some true] (by simp)
  obtain ⟨j', b', hj', ha'⟩ := h [some false] (by simp)
  have h0 : j = 0 := by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  have h0' : j' = 0 := by have := (List.getElem?_eq_some_iff.mp hj').1; simpa using this
  subst h0 h0'
  rw [ha] at ha'
  simp_all

-- The reader keeps empty slots and drops a clause without its terminator.
example : clausesOf [true, false, false, true, false, false, true, true] =
    [[(true, false), (false, true)]] := by decide

-- A single unit has 38 vertices and 37 edges.
example : (treeInst []).1 = 38 ∧ (treeInst []).2.length = 37 := by decide

-- Two columns and one row: a spine of four units, four bars of two units, and two flags at every
-- bar, since both columns are at the end.
example : layout 2 1 (fun _ _ _ => true) =
    [(0, 36), (1, 36), (2, 36), (1, 15), (4, 36), (1, 24), (6, 36), (3, 15), (8, 36), (3, 24),
      (10, 36), (5, 15), (5, 24), (7, 15), (7, 24), (9, 15), (9, 24), (11, 15), (11, 24)] := by
  decide

-- In the inner column a bar has a flag exactly when its literal is absent.
example : flagList 3 1 (fun _ _ b => b) 0 1 true = [] ∧
    flagList 3 1 (fun _ _ b => b) 0 1 false = [(bar 3 1 1 false 1, 15)] := by decide

-- With no inner column, one row is enough to rule out an embedding.
example : ¬ ∃ g, Emb (layout 2 1 fun _ _ _ => true) g := by
  rintro ⟨g, hg⟩
  obtain ⟨σ, h⟩ := exists_signs le_rfl layout_valid hg
  obtain ⟨c, h0, h1, -⟩ := h 0 Nat.one_pos true
  omega

-- With no row, the two columns embed.
example : ∃ g, Emb (layout 2 0 fun _ _ _ => true) g :=
  exists_layout_emb (σ := fun _ => true) le_rfl fun _ h => absurd h (Nat.not_lt_zero _)

#print axioms satDec_polyManyOneRed_binaryTreePartialGridRecognition

end CSLibExtTest.Complexity.NPComplete.BinaryTreePartialGridRecognitionHardness
