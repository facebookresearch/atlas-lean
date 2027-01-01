/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.AnalyticallyLocallyCompact
import Mathlib.Algebra.Ring.Parity

namespace Cslib.Logic.SecondOrderArithmetic.Tests

open FOL

private def pieces (n : ℕ) : Set Unit := if n = 0 then Set.univ else ∅

-- Every set containing i contains zero precisely when i is zero.
-- Only then must j be odd for the selected opens to cover the compact member.
private def coverFormula : Formula 2 0 true :=
  .imp (.allSet (.imp (.mem (.var 0) 0) (.mem Arithmetic.zeroTerm 0)))
    (.exNat (.equal (.var 2) (.func .succ ![.func .add ![.var 0, .var 0]])))

private theorem coverFormula_iff (i j : ℕ) :
    (∀ x ∈ pieces i, ∃ k, j.testBit k = true ∧ x ∈ pieces k) ↔
      coverFormula.Realize ![i, j] Fin.elim0 := by
  change _ ↔ ((∀ S : Set ℕ, i ∈ S → 0 ∈ S) → ∃ n : ℕ, j = n + n + 1)
  have hz : (∀ S : Set ℕ, i ∈ S → 0 ∈ S) ↔ i = 0 :=
    ⟨fun h => (Set.mem_singleton_iff.mp (h {i} rfl)).symm, by rintro rfl S h; exact h⟩
  simp only [hz, ← two_mul, ← odd_iff_exists_bit1]
  simp [pieces, Nat.testBit_zero, Nat.odd_iff]

example : IsAnalyticallyLocallyCompact pieces pieces := by
  apply (isAnalyticallyLocallyCompact_iff _ _).mpr
  refine ⟨?_, ?_, ⟨1, rfl⟩, ?_, ?_, true, coverFormula, coverFormula_iff⟩
  · intro i
    unfold pieces
    split <;> simp
  · intro U _
    rcases U.eq_empty_or_nonempty with h | h
    · exact ⟨∅, by simp [h]⟩
    · exact ⟨{0}, by simp [h.eq_univ, pieces]⟩
  · exact fun i => isCompact_iff_finite_subcover.mp (pieces i).toFinite.isCompact
  · exact fun i => ⟨{i}, by simp⟩

-- Code zero selects no opens, and code two selects just the empty open at index one.
example : ¬ coverFormula.Realize ![0, 0] Fin.elim0 := by
  rw [← coverFormula_iff]
  simp [pieces]

example : ¬ coverFormula.Realize ![0, 2] Fin.elim0 := by
  rw [← coverFormula_iff]
  simp [pieces]

-- The constant whole-space basis misses the required empty member.
example : ¬ IsAnalyticallyLocallyCompact (fun _ => Set.univ) pieces := by
  rintro ⟨_, ⟨_, h⟩, _⟩
  exact Set.univ_nonempty.ne_empty h

end Cslib.Logic.SecondOrderArithmetic.Tests
