/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Routing
public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Forcing

/-!
# Correctness of the board construction

An assignment of the staggered sums chooses detours on a single cycle. In the other
direction the zero strip and the up-point clues force a cycle to realize those sums.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet

private theorem feasible_of_fits (a : ExactHittingSetInstance) (d : BitsAt)
    (h : Fits d (circuit a)) : TruncatedHexagonalSlitherLinkFeasible (board a) := by
  obtain ⟨z, p, hp, hz, H⟩ := realize a d
  apply (feasible_board_iff a).mpr
  refine ⟨z, p, hp, fun x _ _ => hz x, ?_, ?_, ?_⟩
  · intro x y hl hr hy hh he
    have hu := H x y hl hr hy hh
    rw [ite_eq_right (by omega)] at hu
    exact hu.count
  · intro x y k hk he
    have hb := circuit_bounds a hk
    simp only at hb
    have hd := H x y (by omega) (by omega) (by omega) (by omega)
    have ht : Reads d x y k := h _ hk
    rw [Reads, ite_eq_left he] at ht
    rw [ite_eq_left hb.2.1, ht] at hd
    exact hd.count
  · intro c y k hk he
    let x := 2 * c + y % 2
    have hb := circuit_bounds a hk
    change k ≤ 3 ∧ (x + y) % 2 = 0 ∧ 6 ≤ y ∧ y < span a ∧
      y + 8 ≤ x ∧ x + y + 8 ≤ 3 * span a at hb
    have ht : Reads d x y k := h _ hk
    rw [Reads, ite_eq_right (Nat.not_lt.mpr he)] at ht
    have up (u v : ℕ) (l : 6 < u) (r : u < 3 * span a + 5) (t : 4 ≤ v)
        (b : v ≤ span a + 3) (e : (u + v) % 2 ≠ 0) : Across p.edges u v 0 := by
      simpa [e] using H u v l r t b
    have hc := dod_count (c := c) (y := y) x rfl
      (H x y (by omega) (by omega) (by omega) (by omega))
      (up _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (H (x + 2) y (by omega) (by omega) (by omega) (by omega))
      (up _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (H (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega))
      (up _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [ite_eq_left hb.2.1, ite_eq_left (show (x+2+y)%2 = 0 by omega),
      ite_eq_left (show (x+1+(y+1))%2 = 0 by omega)] at hc
    omega

/-- **Exact hitting on the truncated grid.** On each well-formed input the constructed
board has a solution if and only if one can hit each listed set exactly once. -/
theorem board_feasible_iff (a : ExactHittingSetInstance) (ha : ExactHittingSet.WellFormed a) :
    TruncatedHexagonalSlitherLinkFeasible (board a) ↔ ExactHittingSetFeasible a := by
  rw [← fits_circuit_iff a ha]
  exact ⟨fits_of_feasible a, fun ⟨d, h⟩ => feasible_of_fits a d h⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
