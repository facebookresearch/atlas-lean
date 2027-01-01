/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Stubs

/-!
# The four corner scores of a cell

The northwest and southeast turns are mixed. At the other two corners, the exterior
ring provides an opposite ray and thus distinguishes the large sector from the small one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed

open SimpleGraph.UpwardFaces

variable {d : Grid} {P : Placed d} {q : Fin P.k → Fin P.k → Prop} {x y : ℕ}

/-- The signed contribution of the sector at one vertex of a circuit. -/
noncomputable def score (P : Placed d) (q : Fin P.k → Fin P.k → Prop) (i : Fin P.k) : ℤ :=
  1 - weight P.F P.cost q i

open Classical in
/-- For a cell in the grid core, the four corner scores sum to minus two if the selected
side contains the surrounding ring, and to two otherwise. -/
theorem corners (A : Side P.F (P.square x y) q) (h : Core d.1.length x y) :
    P.score q (P.pt x y) + P.score q (P.pt (x + 1) y) +
      P.score q (P.pt (x + 1) (y + 1)) + P.score q (P.pt x (y + 1)) =
    if P.outer q x y then -2 else 2 := by
  have a : x < d.1.length := by unfold Core at h; omega
  have b : y < d.1.length := by unfold Core at h; omega
  have bot : (x, y, false) ∈ links d.1.length := Wall.valid (.inl rfl) a b
  have rt : (x + 1, y, true) ∈ links d.1.length := Wall.valid (.inr (.inl rfl)) a b
  have top : (x, y + 1, false) ∈ links d.1.length := Wall.valid (.inr (.inr (.inl rfl))) a b
  have lt : (x, y, true) ∈ links d.1.length := Wall.valid (.inr (.inr (.inr rfl))) a b
  have se : P.score q (P.pt (x + 1) y) = 0 := by
    have e := (P.ends bot).2
    have f := (P.ends rt).1
    have n := e.2.not_gt
    have val := A.mixed P.switches (x := P.pt (x + 1) y)
      (y := P.atLink (x + 1, y, true) 1) (z := P.atLink (x, y, false) (span d (x, y, false)))
      (.inl (.inr f.1)) (.inl (.inl e.1)) (fun t => n (t.mp f.2))
    exact sub_eq_zero.mpr val.symm
  have nw : P.score q (P.pt x (y + 1)) = 0 := by
    have e := (P.ends lt).2
    have f := (P.ends top).1
    have val := A.mixed P.switches (x := P.pt x (y + 1))
      (y := P.atLink (x, y, true) (span d (x, y, true))) (z := P.atLink (x, y + 1, false) 1)
      (.inr (.inl e.1)) (.inr (.inr f.1)) (fun t => e.2.not_gt (t.mpr f.2))
    exact sub_eq_zero.mpr val.symm
  have sw : P.score q (P.pt x y) = if P.outer q x y then -1 else 1 := by
    let e : Link := (x - 1, y, false)
    have l : e ∈ links d.1.length := by rw [mem_links]; simp [e]; omega
    have t : tip e = (x, y, 0) := by simp [tip, e, Nat.sub_add_cancel (show 1 ≤ x by
      unfold Core at h; omega)]
    have g := (P.ends l).2
    have adj := P.sph.rev ((P.trace l).edge g.1)
    have s := out_reverse A h l (i := x - 1) (j := y) rfl (by
      unfold Core at h; unfold Ring AtCorner; omega)
    rw [t] at g adj s
    have val := A.same_polarity P.switches (x := P.pt x y)
      (y := P.atLink (x, y, false) 1) (z := P.atLink (x, y, true) 1)
      (.inl (.inl (P.ends bot).1.1)) (.inr (.inl (P.ends lt).1.1))
      (iff_of_true (P.ends bot).1.2 (P.ends lt).1.2) adj
      (fun t => g.2.not_gt (t.mp (P.ends bot).1.2))
    unfold score
    split
    · rename_i u; rw [val.1 (s.mpr u)]; decide
    · rename_i u; rw [val.2 (mt s.mp u)]; decide
  have ne : P.score q (P.pt (x + 1) (y + 1)) = if P.outer q x y then -1 else 1 := by
    have l : (x + 1, y + 1, false) ∈ links d.1.length := by
      rw [mem_links]; simp; unfold Core at h; omega
    have g := (P.ends l).1
    have s := out_forward A h l (i := x + 2) (j := y + 1) rfl (by unfold Ring AtCorner; omega)
    have val := A.same_polarity P.switches (x := P.pt (x + 1) (y + 1))
      (y := P.atLink (x, y + 1, false) (span d (x, y + 1, false)))
      (z := P.atLink (x + 1, y, true) (span d (x + 1, y, true)))
      (.inr (.inr (P.ends top).2.1)) (.inl (.inr (P.ends rt).2.1))
      (iff_of_false (P.ends top).2.2.not_gt (P.ends rt).2.2.not_gt)
      ((P.trace l).edge g.1) (fun t => (P.ends top).2.2.not_gt (t.mpr g.2))
    unfold score
    split
    · rename_i u; rw [val.1 (s.mpr u)]; decide
    · rename_i u; rw [val.2 (mt s.mp u)]; decide
  rw [se, nw, sw, ne]
  split <;> decide

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed
