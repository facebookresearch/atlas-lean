/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.EaseOrderingRule
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the greedy EASE ordering rule

* With two vertices, the identity is an output exactly when the entry from vertex `1` into
  vertex `0` is at most the entry from `0` into `1`, and the swap exactly when the reverse holds:
  the entry `C j i` is read from `j` into `i`, the last position carries no condition and the
  diagonal is not read. The concrete two-vertex examples are instances of these two
  characterizations, one with large diagonal entries that would reverse the choice if they were
  read.
* On a three-vertex chain the identity is an output and two other orders are not.
* On a three-vertex matrix with a tie at the first position, two orders are outputs and an order
  placing the third vertex first is not.
* A rotation of three vertices, which is not its own inverse, is an output and its inverse is not:
  the permutation sends each vertex to its position, not each position to its vertex.
* With one vertex no permutation is an output, as the rule needs at least two vertices.
-/

open MathlibExt.Probability.Causality

namespace MathlibExtTest.Probability.Causality.EaseOrderingRule

/-- Proves `IsEaseOrder C π` for a concrete small matrix `C` and permutation `π`, or from a
hypothesis in context: it splits every position, every competing vertex and every entry, then
evaluates the memberships and compares the entries. -/
local macro "ease_check" : tactic => `(tactic| (
  refine ⟨by norm_num, fun k hU => ?_⟩
  rw [isMinOn_iff]
  intro i hi
  rw [Finset.sup'_le_iff]
  intro j hj
  rw [Finset.le_sup'_iff]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all (config := {decide := true}) [Fin.exists_fin_succ] <;> norm_num))

/-- With two vertices, only the first position carries a condition, which compares the entry
read into vertex `0` with the entry read into vertex `1`; the diagonal is not read. -/
private theorem isEaseOrder_refl_iff (C : Matrix (Fin 2) (Fin 2) ℝ) :
    IsEaseOrder C (Equiv.refl _) ↔ C 1 0 ≤ C 0 1 := by
  constructor
  · rintro ⟨-, h⟩
    have h0 := isMinOn_iff.1 (h 0 (by decide)) 1 (by decide)
    simpa (config := {decide := true}) [Finset.sup'_le_iff, Finset.le_sup'_iff] using h0
  · intro hC
    ease_check

/-- With two vertices, placing vertex `1` first is an output exactly when the entry read into
vertex `1` is at most the entry read into vertex `0`. -/
private theorem isEaseOrder_swap_iff (C : Matrix (Fin 2) (Fin 2) ℝ) :
    IsEaseOrder C (Equiv.swap 0 1) ↔ C 0 1 ≤ C 1 0 := by
  constructor
  · rintro ⟨-, h⟩
    have h0 := isMinOn_iff.1 (h 0 (by decide)) 0 (by decide)
    simpa (config := {decide := true}) [Finset.sup'_le_iff, Finset.le_sup'_iff] using h0
  · intro hC
    ease_check

/-- The entry `C j i` is read from `j` into `i`: here vertex `0` receives `1` and vertex `1`
receives `5`, so vertex `0` comes first. -/
example : IsEaseOrder !![(0 : ℝ), 5; 1, 0] (Equiv.refl _) :=
  (isEaseOrder_refl_iff _).2 (by norm_num)

/-- Placing vertex `1` first is not an output for the same matrix. -/
example : ¬ IsEaseOrder !![(0 : ℝ), 5; 1, 0] (Equiv.swap 0 1) := fun h => by
  have h1 := (isEaseOrder_swap_iff _).1 h
  norm_num at h1

/-- Diagonal entries are not read: with `100` and `-100` on the diagonal, which would make
vertex `1` the minimizer if they were, vertex `0` still comes first. -/
example : IsEaseOrder !![(100 : ℝ), 5; 1, -100] (Equiv.refl _) :=
  (isEaseOrder_refl_iff _).2 (by norm_num)

example : ¬ IsEaseOrder !![(100 : ℝ), 5; 1, -100] (Equiv.swap 0 1) := fun h => by
  have h1 := (isEaseOrder_swap_iff _).1 h
  norm_num at h1

/-- A chain `0 → 1 → 2`: entries are `1` from a vertex into a later one, `1 / 2` into an
earlier one, and `7` on the diagonal. -/
private noncomputable abbrev chain : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7, 1, 1; 1 / 2, 7, 1; 1 / 2, 1 / 2, 7]

example : IsEaseOrder chain (Equiv.refl _) := by
  ease_check

/-- Placing vertex `1` first fails at the first position. -/
example : ¬ IsEaseOrder chain (Equiv.swap 0 1) := by
  rintro ⟨-, h⟩
  have h0 := isMinOn_iff.1 (h 0 (by decide)) 0 (by decide)
  rw [Finset.sup'_le_iff] at h0
  have h1 := h0 0 (by decide)
  rw [Finset.le_sup'_iff] at h1
  simp (config := {decide := true}) [Fin.exists_fin_succ] at h1
  norm_num at h1

/-- Placing vertex `2` before vertex `1` fails at the second position. -/
example : ¬ IsEaseOrder chain (Equiv.swap 1 2) := by
  rintro ⟨-, h⟩
  have h0 := isMinOn_iff.1 (h 1 (by decide)) 1 (by decide)
  rw [Finset.sup'_le_iff] at h0
  have h1 := h0 1 (by decide)
  rw [Finset.le_sup'_iff] at h1
  simp (config := {decide := true}) [Fin.exists_fin_succ] at h1
  norm_num at h1

/-- Two sources `0` and `1` with a common child `2`: the sources tie at the first position. -/
private noncomputable abbrev fork : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / 4, 1; 1 / 4, 0, 1; 1 / 2, 1 / 2, 0]

/-- Ties allow several outputs: placing either source first gives an output. -/
example : IsEaseOrder fork (Equiv.refl _) ∧ IsEaseOrder fork (Equiv.swap 0 1) := by
  constructor <;> ease_check

/-- Placing the child `2` first is not an output. -/
example : ¬ IsEaseOrder fork (Equiv.swap 0 2) := by
  rintro ⟨-, h⟩
  have h0 := isMinOn_iff.1 (h 0 (by decide)) 0 (by decide)
  rw [Finset.sup'_le_iff] at h0
  have h1 := h0 0 (by decide)
  rw [Finset.le_sup'_iff] at h1
  simp (config := {decide := true}) [Fin.exists_fin_succ] at h1
  norm_num at h1

/-- A matrix whose greedy order is vertex `2`, then vertex `0`, then vertex `1`. -/
private noncomputable abbrev rotated : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7, 1, 1 / 2; 1 / 2, 7, 1 / 2; 1, 1, 7]

/-- The rotation sends vertex `0` to position `1`, vertex `1` to position `2` and vertex `2` to
position `0`, so it places vertex `2` first, then `0`, then `1`: the greedy order. -/
example : IsEaseOrder rotated (finRotate 3) := by
  ease_check

/-- The inverse rotation, which would be the output if a permutation sent positions to vertices,
places vertex `1` first and fails at the first position. -/
example : ¬ IsEaseOrder rotated (finRotate 3).symm := by
  rintro ⟨-, h⟩
  have h0 := isMinOn_iff.1 (h 0 (by decide)) 2 (by decide)
  rw [Finset.sup'_le_iff] at h0
  have h1 := h0 0 (by decide)
  rw [Finset.le_sup'_iff] at h1
  simp (config := {decide := true}) [Fin.exists_fin_succ] at h1
  norm_num at h1

/-- With a single vertex no permutation is an output. -/
example (C : Matrix (Fin 1) (Fin 1) ℝ) (π : Equiv.Perm (Fin 1)) : ¬ IsEaseOrder C π :=
  fun h => absurd h.1 (by norm_num)

end MathlibExtTest.Probability.Causality.EaseOrderingRule
