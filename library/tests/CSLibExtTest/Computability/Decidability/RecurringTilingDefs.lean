/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.RecurringTilingDefs

/-! # Tests for recurring tiling below the diagonal -/

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability.RecurringTiling

#print axioms RecurringTilingInstance.IsPositive
#print axioms RecurringTilingInstance.isPositive_iff

private def filler : WangTile Bool := ⟨false, false, false, false⟩

private def withFiller (mark : WangTile Bool) : RecurringTilingInstance where
  Color := Bool
  finite := inferInstance
  tiles := {mark, filler}
  designated := ⟨mark, by simp⟩

-- A mark on the diagonal may have unmatched north and west edges.
private def corner : WangTile Bool := ⟨true, false, false, true⟩

example : (withFiller corner).IsPositive := by
  apply (RecurringTilingInstance.isPositive_iff _).mpr
  let D : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
  let f : D → (withFiller corner).tiles := fun p =>
    if p.1.1 = p.1.2 then (withFiller corner).designated else ⟨filler, by
      change filler ∈ ({corner, filler} : Finset (WangTile Bool))
      simp⟩
  refine ⟨f, (WangTile.isValidOn_iff f).mpr ⟨?_, ?_⟩, ?_⟩
  · intro p q h
    have hq := q.property.2
    rw [h] at hq
    change p.1.2 + 1 ≤ p.1.1 + 0 at hq
    have hp : p.1.1 ≠ p.1.2 := by omega
    simp only [f, ite_eq_right hp]
    split <;> rfl
  · intro p q h
    have hp := p.property.2
    have hq : q.1.1 ≠ q.1.2 := by
      rw [h]
      change p.1.1 + 1 ≠ p.1.2 + 0
      omega
    simp only [f, ite_eq_right hq]
    split <;> rfl
  · intro j
    exact ⟨⟨(j, j), Int.natCast_nonneg j, le_rfl⟩, rfl, ite_eq_left rfl⟩

-- A mark with an unmatched south edge can occur in row zero but not in row one.
private def bottom : WangTile Bool := ⟨false, false, true, false⟩

example : ¬(withFiller bottom).IsPositive := by
  intro h
  obtain ⟨f, valid, rows⟩ := (RecurringTilingInstance.isPositive_iff _).mp h
  obtain ⟨p, hj, hm⟩ := rows 1
  have hp := p.property.2
  let q : {r : ℤ × ℤ // 0 ≤ r.2 ∧ r.2 ≤ r.1} := ⟨(p.1.1, 0), le_rfl, by
    change (0 : ℤ) ≤ p.1.1
    omega⟩
  have hn := (WangTile.isValidOn_iff f).mp valid |>.1 q p (by
    apply Prod.ext <;> simp [q, hj])
  rw [hm] at hn
  have colors : ∀ t ∈ ({bottom, filler} : Finset (WangTile Bool)), t.north = false := by decide
  exact Bool.false_ne_true ((colors _ (f q).property).symm.trans hn)

end CSLibExtTest.Computability.Decidability.RecurringTiling
