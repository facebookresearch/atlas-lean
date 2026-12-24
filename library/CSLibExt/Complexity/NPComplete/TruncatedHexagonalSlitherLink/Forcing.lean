/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Clues

/-!
# Propagation from the zero strip

A one-side clue at an up-point without an upward link forces both horizontal links. The
down-point between two such up-points then cannot have a downward link. This propagates
through a region that shrinks by one position on either side at each row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet

private theorem occ_le (E : List (Sym2 Point)) (u v : Point) : occ E u v ≤ 1 := by
  unfold occ; split <;> decide

variable {a : ExactHittingSetInstance} {z : Point} {w : (Graph (board a)).Walk z z}

private theorem between (hw : w.IsCycle) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (l : Across w.edges (x - 1) y 0) (r : Across w.edges (x + 1) y 0) :
    Across w.edges x y (occ w.edges (east x y) (pole x y)) := by
  have hl : occ w.edges (west x y) (west x y).swap = 1 := by
    rw [occ_comm]
    simpa [west, east, Nat.sub_add_cancel hx] using l.r
  have hr : occ w.edges (east x y) (east x y).swap = 1 := by
    rw [occ_comm]
    simpa [west, east] using r.l
  have H := flag_degrees hw hx hy
  have := occ_le w.edges (pole x y) (pole x y).swap
  dsimp only at H
  constructor <;> omega

private theorem forced_up (hw : w.IsCycle) (h : Requests a w.edges) (y : ℕ)
    (hy : 4 ≤ y) (hh : y ≤ span a + 3) (x : ℕ) (hl : y + 3 ≤ x)
    (hr : x + y ≤ 3 * span a + 8) (hp : (x + y) % 2 = 1) : Across w.edges x y 0 := by
  induction y, hy using Nat.le_induction generalizing x with
  | base =>
    have hc := h.zero x (by omega) (by omega)
    rw [tri_count] at hc
    have hz := flag_degrees hw (show 0 < x by omega) (show 0 < 3 by decide)
    have hb := occ_le w.edges (pole x 3) (pole x 3).swap
    dsimp only at hz
    have he : occ w.edges (pole x 3) (pole x 3).swap = 0 := by omega
    have eq : pole x 4 = (pole x 3).swap := by
      simp [pole, hp, show (x+3)%2 = 0 by omega]
    have hv : occ w.edges (pole x 4) (pole x 4).swap = 0 := by
      rw [eq, Prod.swap_swap, occ_comm]; exact he
    have H := flag_degrees hw (show 0 < x by omega) (show 0 < 4 by decide)
    dsimp only at H
    have hu := h.up x 4 (by omega) (by omega) le_rfl hh hp
    rw [tri_count] at hu
    have l := occ_le w.edges (west x 4) (west x 4).swap
    have r := occ_le w.edges (east x 4) (east x 4).swap
    constructor <;> omega
  | succ y hy ih =>
    have hd := between hw (show 0 < x by omega) (show 0 < y by omega)
      (ih (by omega) (x - 1) (by omega) (by omega) (by omega))
      (ih (by omega) (x + 1) (by omega) (by omega) (by omega))
    have eq : pole x (y+1) = (pole x y).swap := by
      simp [pole, hp, show (x + y) % 2 = 0 by omega]
    have hv : occ w.edges (pole x (y+1)) (pole x (y+1)).swap = 0 := by
      rw [eq, Prod.swap_swap, occ_comm]; exact hd.v
    have H := flag_degrees hw (show 0 < x by omega) (show 0 < y+1 by omega)
    dsimp only at H
    have hu := h.up x (y+1) (by omega) (by omega) (by omega) hh hp
    rw [tri_count] at hu
    have l := occ_le w.edges (west x (y+1)) (west x (y+1)).swap
    have r := occ_le w.edges (east x (y+1)) (east x (y+1)).swap
    constructor <;> omega

/-- A signal read at a down-point is the indicator of the east-to-vertical side. -/
def signal (E : List (Sym2 Point)) : BitsAt :=
  fun x y => ⟨occ E (east x y) (pole x y), by unfold occ; split <;> decide⟩

/-- **Horizontal propagation in the interior.** Every down-point in the smaller region
carries the detour recorded by `signal`. -/
theorem forced_down (hw : w.IsCycle) (h : Requests a w.edges) {x y : ℕ}
    (hy : 4 ≤ y) (hh : y ≤ span a + 3) (hl : y + 4 ≤ x)
    (hr : x + y ≤ 3 * span a + 7) (hp : (x + y) % 2 = 0) :
    Across w.edges x y (signal w.edges x y).val :=
  between hw (by omega) (by omega)
    (forced_up hw h y hy hh _ (by omega) (by omega) (by omega))
    (forced_up hw h y hy hh _ (by omega) (by omega) (by omega))

/-- **Soundness of the board.** Any satisfying cycle yields a consistent assignment of
all staggered sums and pins, independent of what it does near the boundary. -/
theorem fits_of_feasible (a : ExactHittingSetInstance)
    (h : TruncatedHexagonalSlitherLinkFeasible (board a)) : ∃ d, Fits d (circuit a) := by
  obtain ⟨z, w, hw, H⟩ := (feasible_board_iff a).mp h
  refine ⟨signal w.edges, ?_⟩
  rintro ⟨x, y, k⟩ hk
  have hb := circuit_bounds a hk
  simp only at hb
  have h₀ := forced_down hw H (x := x) (y := y) (by omega) (by omega) (by omega)
    (by omega) hb.2.1
  simp only [Reads]
  split
  · rename_i he
    have := H.pin x y k hk he
    rw [h₀.count] at this
    omega
  · rename_i he
    have eq : x = 2 * (x / 2) + y % 2 := by omega
    have hs := H.sum (x/2) y k (by rwa [← eq]) (by omega)
    have hc := dod_count x eq h₀
      (forced_up hw H _ (by omega) (by omega) _ (by omega) (by omega) (by omega))
      (forced_down hw H (x := x+2) (y := y) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (forced_up hw H _ (by omega) (by omega) _ (by omega) (by omega) (by omega))
      (forced_down hw H (x := x+1) (y := y+1) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (forced_up hw H _ (by omega) (by omega) _ (by omega) (by omega) (by omega))
    omega

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
