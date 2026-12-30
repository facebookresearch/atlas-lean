/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Zhed

/-! # Tests for ZHED -/

namespace MetaMathlibExt.Complexity.NPComplete.Zhed

-- One tile numbered `1` next to the target.
private def near : ZhedInstance := ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], (0, 1))

-- The same tile, with the target one square too far.
private def far : ZhedInstance := ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], (0, 2))

-- Two tiles that reach the target together: a move passes over filled squares.
private def pair : ZhedInstance :=
  ([[1, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], (0, 3))

example : WellFormed near ∧ ZhedFeasible near :=
  ⟨by unfold WellFormed; decide, [((0, 0), 3)], by decide, by decide, by decide⟩

example : ZhedFeasible pair := ⟨[((0, 0), 3), ((0, 1), 3)], by decide, by decide, by decide⟩

-- The first move alone fills the first empty square and does not reach the target.
example : ((0, 2) : ℤ × ℤ) ∈ play pair [((0, 0), 3)] ∧ (0, 3) ∉ play pair [((0, 0), 3)] := by
  decide

private theorem far_tile {r c : ℕ} (h : 0 < entry far r c) : r = 0 ∧ c = 0 := by
  rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | c <;> simp [entry, far] at h ⊢

-- A tile moves at most once, so a single tile numbered `1` does not reach distance `2`.
example : ¬ ZhedFeasible far := by
  rintro ⟨ms, hnd, hp, ht⟩
  have h0 : ∀ m ∈ ms, m.1 = (0, 0) := fun m hm => Prod.ext (far_tile (hp m hm)).1
    (far_tile (hp m hm)).2
  match ms, hnd, h0, ht with
  | [], _, _, ht => exact absurd ht (by decide)
  | [(p, d)], _, h0, ht =>
    obtain rfl : p = (0, 0) := h0 _ List.mem_cons_self
    revert d
    decide
  | m :: m' :: ms, hnd, h0, _ =>
    have h₁ := h0 m List.mem_cons_self
    have h₂ := h0 m' (List.mem_cons_of_mem _ List.mem_cons_self)
    simp [h₁, h₂] at hnd

example : zhedDec ∈ MetaMathlibExt.ComplexityTheory.NP := zhed_npComplete.1

end MetaMathlibExt.Complexity.NPComplete.Zhed
