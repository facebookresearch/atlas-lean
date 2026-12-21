/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartialGridRecognitionPartialGridRecognitionMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# PARTIAL GRID GRAPH RECOGNITION certificate tests

The NP verifier must certify a graph with isolated vertices and reject a triangle,
a malformed edge list, and an undecodable input.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartialGridRecognition

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition
open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding (Graph
  UnitLengthTreeGridEmbeddingInstance UnitLengthTreeGridEmbeddingFeasible)

private def pathWithIsolates : UnitLengthTreeGridEmbeddingInstance :=
  (1024, [(0, 1), (1, 2)])

private def reversedDuplicate : UnitLengthTreeGridEmbeddingInstance :=
  (3, [(0, 1), (1, 0)])

private theorem acceptsPath :
    partialGridRecognitionDec (bitEncode pathWithIsolates) = true := by
  classical
  rw [partialGridRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have : ∀ e ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)),
        e.1 < 1024 ∧ e.2 < 1024 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ [(0, 1), (1, 2)] := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    exact ⟨by decide, this⟩
  · unfold UnitLengthTreeGridEmbeddingFeasible
    rw [SimpleGraph.isContained_iff_exists_le_comap]
    let f (v : Fin 1024) (j : Fin 2) : ℤ := if j = 0 then v.val else 0
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro u v h
      exact Fin.ext (by simpa [f] using congrFun h 0)
    · intro u v h
      change u ≠ v ∧
        ((u.val, v.val) ∈ [(0, 1), (1, 2)] ∨ (v.val, u.val) ∈ [(0, 1), (1, 2)]) at h
      change (StatMech.Lattice.hypercubicLattice 2).Adj (f u) (f v)
      rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h.2 with (h | h) | (h | h) <;> obtain ⟨h₁, h₂⟩ := h <;>
        simp [f, h₁, h₂]

private theorem rejectsDuplicate :
    partialGridRecognitionDec (bitEncode reversedDuplicate) = false := by
  rw [partialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact (hw.2 (0, 1) (by simp [reversedDuplicate])).2.2.2 (by simp [reversedDuplicate])

private def triangle : UnitLengthTreeGridEmbeddingInstance :=
  (3, [(0, 1), (1, 2), (0, 2)])

private theorem flipsParity {a b : StatMech.Lattice.Site 2}
    (h : (StatMech.Lattice.hypercubicLattice 2).Adj a b) :
    (a 0 + a 1) % 2 ≠ (b 0 + b 1) % 2 := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two] at h
  have h' : ((a 0 - b 0).natAbs = 0 ∧ (a 1 - b 1).natAbs = 1) ∨
      ((a 1 - b 1).natAbs = 0 ∧ (a 0 - b 0).natAbs = 1) := by omega
  rcases h' with ⟨hz, ho⟩ | ⟨hz, ho⟩
  · have hz' := Int.natAbs_eq_zero.mp hz
    change (a 1 - b 1).natAbs = (1 : ℤ).natAbs at ho
    rcases Int.natAbs_eq_iff.mp ho with h₁ | h₁ <;> omega
  · have hz' := Int.natAbs_eq_zero.mp hz
    change (a 0 - b 0).natAbs = (1 : ℤ).natAbs at ho
    rcases Int.natAbs_eq_iff.mp ho with h₁ | h₁ <;> omega

private theorem rejectsTriangle : partialGridRecognitionDec (bitEncode triangle) = false := by
  rw [partialGridRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp h
  have edge {u v : Fin 3} (hne : u ≠ v) (he : (u.val, v.val) ∈ triangle.2) :
      (Graph triangle).Adj u v := ⟨hne, Or.inl he⟩
  have h₀₁ := flipsParity (hf (edge (u := 0) (v := 1) (by decide) (by decide)))
  have h₁₂ := flipsParity (hf (edge (u := 1) (v := 2) (by decide) (by decide)))
  have h₀₂ := flipsParity (hf (edge (u := 0) (v := 2) (by decide) (by decide)))
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode pathWithIsolates).length ∧
      R (bitEncode pathWithIsolates, w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode reversedDuplicate).length →
      R (bitEncode reversedDuplicate, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false := by
  obtain ⟨p, R, hpoly, hR⟩ := partialGridRecognition_mem_NP
  have rejects (x : List Bool) (hx : partialGridRecognitionDec x = false) (w : List Bool)
      (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    cases ha : R (x, w)
    · rfl
    · have := (hR x).mpr ⟨w, hw, ha⟩
      simp [hx] at this
  exact ⟨p, R, hpoly, (hR _).mp acceptsPath, rejects _ rejectsDuplicate,
    rejects _ rejectsTriangle, rejects [] rfl⟩

end CSLibExtTest.Complexity.NPComplete.PartialGridRecognition
