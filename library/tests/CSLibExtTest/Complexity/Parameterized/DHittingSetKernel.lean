/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Parameterized.DHittingSetKernel

/-!
# Boundary cases for the bounded-width Hitting Set kernel
-/

namespace CSLibExtTest.Complexity.Parameterized.DHittingSetKernel

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HittingSet
open WantedExt.TheoryOfComputation.DHittingSetKernel

-- The input label is unbounded, but a single kernel and bit bound work for all labels.
-- Repeated singleton rows are feasible; one extra empty row changes the answer.
example : ∃ (K : HittingSetInstance → HittingSetInstance) (b : ℕ), IsPolyTime K ∧ ∀ a : ℕ,
    let yes := K (a + 1, [[a], [a]], 1)
    let no := K (a + 1, [[], [a], [a]], 1)
    yes.1 = 1 ∧ yes.2.1.length ≤ 1 ∧ HittingSetFeasible yes ∧ (bitEncode yes).length ≤ b ∧
      no.1 = 1 ∧ no.2.1.length ≤ 1 ∧ ¬HittingSetFeasible no := by
  obtain ⟨K, q, hK, spec⟩ := d_hitting_set_has_polynomial_kernel 1 (by decide)
  refine ⟨K, q.eval 1, hK, fun a => ?_⟩
  let y : HittingSetInstance := (a + 1, [[a], [a]], 1)
  let n : HittingSetInstance := (a + 1, [[], [a], [a]], 1)
  obtain ⟨wy, _, _, ey, ry, uy, bylen⟩ := spec y (by simp [y, WellFormed]) (by simp [y])
  obtain ⟨wn, _, _, en, rn, un, _⟩ := spec n (by simp [n, WellFormed]) (by simp [n])
  have hy : HittingSetFeasible y := by
    refine ⟨{⟨a, Nat.lt_succ_self a⟩}, by simp [y], ?_⟩
    intro r hr
    have er : r = [a] := by simpa [y] using hr
    simp [er]
  have hn : ¬HittingSetFeasible n := by
    rintro ⟨t, _, ht⟩
    simpa using ht [] (by simp [n])
  have pos {j : HittingSetInstance} (h : WellFormed j) : 0 < j.1 := h.2.1.trans_le h.2.2
  change (K y).1 = 1 ∧ _ ∧ _ ∧ _ ∧ (K n).1 = 1 ∧ _
  refine ⟨?_, ?_, ey.mp hy, bylen, ?_, ?_, fun h => hn (en.mpr h)⟩
  · exact Nat.le_antisymm (by simpa [y] using uy) (pos wy)
  · simpa [y] using ry
  · exact Nat.le_antisymm (by simpa [n] using un) (pos wn)
  · simpa [n] using rn

-- Pairwise intersections alone do not certify a common hit: no budget-one witness hits
-- all three edges of a triangle. The kernel must preserve this even when no row is empty.
example : ∃ J : HittingSetInstance, WellFormed J ∧ J.2.2 = 1 ∧ ¬HittingSetFeasible J := by
  let I : HittingSetInstance := (3, [[0, 1], [1, 2], [2, 0]], 1)
  obtain ⟨K, _, _, spec⟩ := d_hitting_set_has_polynomial_kernel 2 (by decide)
  obtain ⟨hw, _, hk, he, _⟩ := spec I (by unfold I WellFormed; decide) (by unfold I; decide)
  refine ⟨K I, hw, Nat.le_antisymm hk hw.2.1, fun h => ?_⟩
  obtain ⟨s, hs, hit⟩ := he.mpr h
  obtain ⟨a, ha, ha'⟩ := hit [0, 1] (by simp [I])
  obtain ⟨b, hb, hb'⟩ := hit [1, 2] (by simp [I])
  obtain ⟨c, hc, hc'⟩ := hit [2, 0] (by simp [I])
  have hab := Finset.card_le_one.mp hs a ha b hb
  have hac := Finset.card_le_one.mp hs a ha c hc
  grind

end CSLibExtTest.Complexity.Parameterized.DHittingSetKernel
