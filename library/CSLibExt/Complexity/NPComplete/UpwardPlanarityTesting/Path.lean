/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Square

/-!
# Transporting a side along an off-circuit path

A vertex off a circuit has one side label on its whole star. On a link meeting the
circuit at just one end, read that label from the first or last ray of the bare path.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed

open SimpleGraph.UpwardFaces

variable {d : Grid} {P : Placed d} {q c : Fin P.k → Fin P.k → Prop} {i j : Fin P.k}
    {e : Link} {x y : ℕ}

/-- Some incident face of `i` belongs to the selected side. -/
def color (P : Placed d) (q : Fin P.k → Fin P.k → Prop) (i : Fin P.k) :=
  ∃ j, Edge P.F i j ∧ q i j

/-- The side of a ray starting at an off-circuit vertex is the side of that vertex. -/
theorem start_color (A : Side P.F c q) (h : ¬∃ j, c i j) (e : Edge P.F i j) :
    q i j ↔ P.color q i := by
  refine ⟨fun p => ⟨j, e, p⟩, ?_⟩
  rintro ⟨k, g, u⟩
  exact (A.same h g e).mp u

/-- The side of a ray ending at an off-circuit vertex is the side of that vertex. -/
theorem end_color (A : Side P.F c q) (h : ¬∃ i, c j i) (e : Edge P.F i j) :
    q i j ↔ P.color q j := by
  obtain ⟨k, f⟩ := e
  exact (A.turn f).trans (start_color A h ⟨i, A.rot f⟩)

/-- A link with its intermediate vertices outside a circuit has the same side on its
first forward ray and last reverse ray, provided at least one endpoint is also outside. -/
theorem link_color (A : Side P.F c q) (h : e ∈ links d.1.length)
    (m : ∀ i, P.Mid e i → ¬∃ j, c i j)
    (endpt : (¬∃ j, c (P.rank (tail e)) j) ∨ (¬∃ j, c (P.rank (tip e)) j)) :
    q (P.rank (tail e)) (P.atLink e 1) ↔ q (P.rank (tip e)) (P.atLink e (span d e)) := by
  have edge (i : ℕ) (hi : i ≤ span d e) := (P.step_dir h hi).1
  have rev (i : ℕ) (hi : i ≤ span d e) :
      q (P.atLink e i) (P.atLink e (i + 1)) ↔ q (P.atLink e (i + 1)) (P.atLink e i) := by
    by_cases s : i < span d e
    · have n := m _ ⟨i, s, rfl⟩
      exact (end_color A n (edge i hi)).trans (start_color A n (A.rev (edge i hi))).symm
    by_cases r : i = 0
    · have eq : P.atLink e i = P.rank (tail e) := by rw [r, P.first]
      have eq' : P.atLink e (i + 1) = P.rank (tip e) := by rw [show i = span d e by omega, P.last]
      rw [← eq, ← eq'] at endpt
      rcases endpt with n | n
      · exact (start_color A n (edge i hi)).trans (end_color A n (A.rev (edge i hi))).symm
      · exact (end_color A n (edge i hi)).trans (start_color A n (A.rev (edge i hi))).symm
    have n := m (P.atLink e i) ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
    exact (start_color A n (edge i hi)).trans (end_color A n (A.rev (edge i hi))).symm
  have path (i) (hi : i ≤ span d e) :
      q (P.atLink e 0) (P.atLink e 1) ↔ q (P.atLink e (i + 1)) (P.atLink e i) := by
    induction i with
    | zero => exact rev 0 hi
    | succ i ih =>
      have n := m _ ⟨i, hi, rfl⟩
      exact (ih (by omega)).trans ((A.same n (A.rev (edge i (by omega)))
        (edge (i + 1) hi)).trans (rev (i + 1) hi))
  simpa only [P.first, P.last] using path (span d e) le_rfl

/-- A link entirely away from a cell joins two vertices of the same color. -/
theorem along (A : Side P.F (P.square x y) q) (a : x < d.1.length) (b : y < d.1.length)
    (h : e ∈ links d.1.length) (n : ¬Wall x y e)
    (l : ¬∃ j, P.square x y (P.rank (tail e)) j) (r : ¬∃ j, P.square x y (P.rank (tip e)) j) :
    P.color q (P.rank (tail e)) ↔ P.color q (P.rank (tip e)) := by
  have z := link_color A h (fun _ => P.off_wall a b h n) (.inl l)
  exact (start_color A l ((P.trace h).edge (P.ends h).1.1)).symm.trans
    (z.trans (start_color A r (A.rev ((P.trace h).edge (P.ends h).2.1))))

/-- The sector label of the first forward ray along a non-wall link whose tip is off
the cell circuit equals the color at that tip. -/
theorem forward_color (A : Side P.F (P.square x y) q) (a : x < d.1.length) (b : y < d.1.length)
    (h : e ∈ links d.1.length) (n : ¬Wall x y e)
    (r : ¬∃ j, P.square x y (P.rank (tip e)) j) :
    q (P.rank (tail e)) (P.atLink e 1) ↔ P.color q (P.rank (tip e)) := by
  exact (link_color A h (fun _ => P.off_wall a b h n) (.inr r)).trans
    (start_color A r (A.rev ((P.trace h).edge (P.ends h).2.1)))

/-- The sector label of the first reverse ray along a non-wall link whose tail is off
the cell circuit equals the color at that tail. -/
theorem backward_color (A : Side P.F (P.square x y) q) (a : x < d.1.length) (b : y < d.1.length)
    (h : e ∈ links d.1.length) (n : ¬Wall x y e)
    (l : ¬∃ j, P.square x y (P.rank (tail e)) j) :
    q (P.rank (tip e)) (P.atLink e (span d e)) ↔ P.color q (P.rank (tail e)) := by
  exact (link_color A h (fun _ => P.off_wall a b h n) (.inl l)).symm.trans
    (start_color A l ((P.trace h).edge (P.ends h).1.1))

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed
