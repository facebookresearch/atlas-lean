/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian paths with prescribed endpoints: membership tests

The endpoints may coincide on one vertex. With two vertices the edge can be traversed
backwards, but neither returning to the start nor listing the same edge twice is allowed.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete HamiltonianPathBetweenTwoPoints

example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((1, [], 0, 0) : HamiltonianPathBetweenTwoPointsInstance)) = true := by
  classical
  simp only [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, HamiltonianCycleUndirected.WellFormed], by decide, by decide,
    .nil, SimpleGraph.Walk.IsHamiltonian.of_subsingleton⟩

private def backwards : HamiltonianPathBetweenTwoPointsInstance := (2, [(1, 0)], 0, 1)

private theorem backwards_accepted : hamiltonianPathBetweenTwoPointsDec
    (bitEncode backwards) = true := by
  classical
  simp only [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [backwards, WellFormed, HamiltonianCycleUndirected.WellFormed], by decide,
    by decide, .cons (v := ⟨1, by decide⟩) ?_ .nil, ?_⟩
  · simp [Graph, backwards, Cslib.Complexity.Karp.edgeGraph]
  · intro a
    change Fin 2 at a
    fin_cases a <;> decide

example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((2, [(1, 0)], 0, 0) : HamiltonianPathBetweenTwoPointsInstance)) = false := by
  classical
  simp only [hamiltonianPathBetweenTwoPointsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hu, hv, p, hp⟩
  have hl := hp.length_add_one_eq
  rw [(hp.isPath.nil_iff_eq.mpr rfl).length_eq_zero] at hl
  simp at hl

example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((2, [(1, 0), (0, 1)], 0, 1) : HamiltonianPathBetweenTwoPointsInstance)) =
      false := by
  classical
  simp [hamiltonianPathBetweenTwoPointsDec, WellFormed, HamiltonianCycleUndirected.WellFormed]

example : hamiltonianPathBetweenTwoPointsDec
    (bitEncode ((2, [(1, 0)], 0, 2) : HamiltonianPathBetweenTwoPointsInstance)) = false := by
  classical
  simp [hamiltonianPathBetweenTwoPointsDec, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode backwards).length ∧
      R (bitEncode backwards, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianPathBetweenTwoPoints_mem_NP
  refine ⟨p, R, hR, (h _).mp backwards_accepted, fun w hw => ?_⟩
  have hd : bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) [true] = none := rfl
  by_contra! hbad
  have ha := (h [true]).mpr ⟨w, hw, by simpa using hbad⟩
  simp [hamiltonianPathBetweenTwoPointsDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
