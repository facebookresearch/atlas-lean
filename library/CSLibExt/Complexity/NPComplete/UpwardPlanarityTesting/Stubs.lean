/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Ring

/-!
# Consistent traversal of the core cells

The sector identity at one endpoint of a shared link equates the sides containing the
exterior rim for any two neighboring core cells. This fixes a single sign convention
without prescribing the clockwise order of the drawing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed

open SimpleGraph.UpwardFaces

variable {d : Grid} {P : Placed d} {q u : Fin P.k → Fin P.k → Prop} {x y : ℕ}

private theorem east (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    (B : Side P.F (P.square (x + 1) y) u) (k : Core d.1.length (x + 1) y) :
    P.outer q x y ↔ P.outer u (x + 1) y := by
  have ab : (x, y, false) ∈ links d.1.length := by rw [mem_links]; simp; unfold Core at h; omega
  have be : (x + 1, y, false) ∈ links d.1.length := by
    rw [mem_links]; simp; unfold Core at k; omega
  have bc : (x + 1, y, true) ∈ links d.1.length := by
    rw [mem_links]; simp; unfold Core at h; omega
  let z := P.atLink (x, y, false) (span d (x, y, false))
  let w := P.atLink (x + 1, y, false) 1
  let v := P.atLink (x + 1, y, true) 1
  have fv : P.square x y (P.pt (x + 1) y) v := .inl (.inr (P.ends bc).1.1)
  have fz : P.square x y z (P.pt (x + 1) y) := .inl (.inl (P.ends ab).2.1)
  have fw : P.square (x + 1) y (P.pt (x + 1) y) w := .inl (.inl (P.ends be).1.1)
  have fv' : P.square (x + 1) y v (P.pt (x + 1) y) := .inr (.inl (P.ends bc).1.1)
  have zw : z < w := lt_trans (b := P.pt (x + 1) y) (P.ends ab).2.2 (P.ends be).1.2
  have eq := Sector.cyclic P.sph (A.sector fv fz) (B.sector fw fv') (A.loop.edge fv)
    (P.sph.rev (A.loop.edge fz)) (B.loop.edge fw) zw.ne'
  have first := out_forward A h be (i := x + 2) (j := y) rfl
    (by unfold Ring AtCorner; omega)
  have second := out_reverse B k ab (i := x) (j := y) rfl (by unfold Ring AtCorner; omega)
  exact first.symm.trans (eq.trans second)

private theorem north (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    (B : Side P.F (P.square x (y + 1)) u) (k : Core d.1.length x (y + 1)) :
    P.outer q x y ↔ P.outer u x (y + 1) := by
  have ab : (x, y, true) ∈ links d.1.length := by rw [mem_links]; simp; unfold Core at h; omega
  have be : (x, y + 1, true) ∈ links d.1.length := by
    rw [mem_links]; simp; unfold Core at k; omega
  have bc : (x, y + 1, false) ∈ links d.1.length := by
    rw [mem_links]; simp; unfold Core at h; omega
  let w := P.atLink (x, y, true) (span d (x, y, true))
  let z := P.atLink (x, y + 1, true) 1
  let v := P.atLink (x, y + 1, false) 1
  have fv : P.square x (y + 1) (P.pt x (y + 1)) v := .inl (.inl (P.ends bc).1.1)
  have fz : P.square x (y + 1) z (P.pt x (y + 1)) := .inr (.inl (P.ends be).1.1)
  have fw : P.square x y (P.pt x (y + 1)) w := .inr (.inl (P.ends ab).2.1)
  have fv' : P.square x y v (P.pt x (y + 1)) := .inr (.inr (P.ends bc).1.1)
  have wz : w < z := lt_trans (b := P.pt x (y + 1)) (P.ends ab).2.2 (P.ends be).1.2
  have eq := Sector.cyclic P.sph (B.sector fv fz) (A.sector fw fv') (B.loop.edge fv)
    (P.sph.rev (B.loop.edge fz)) (A.loop.edge fw) wz.ne
  have first := out_forward A h be (i := x) (j := y + 2) rfl
    (by unfold Ring AtCorner; omega)
  have second := out_reverse B k ab (i := x) (j := y) rfl (by unfold Ring AtCorner; omega)
  exact first.symm.trans (eq.symm.trans second)

/-- Choose a side of each counterclockwise cell circuit on the grid core. The sides
containing their respective outer rims all have the same truth value. -/
theorem uniform (P : Placed d) : ∃ t : Prop, ∀ x y, Core d.1.length x y →
    ∃ q, Side P.F (P.square x y) q ∧ (P.outer q x y ↔ t) := by
  have get (i j) (h : Core d.1.length i j) : ∃ q, Side P.F (P.square i j) q := by
    unfold Core at h
    exact (P.circuit (by omega) (by omega)).cut P.sph
  by_cases valid : Core d.1.length 2 2
  · obtain ⟨base, hbase⟩ := get 2 2 valid
    let t := P.outer base 2 2
    let R (i j : ℕ) := ∃ q, Side P.F (P.square i j) q ∧ (P.outer q i j ↔ t)
    have row (i : ℕ) (h : Core d.1.length i 2) : R i 2 := by
      have lo := h.1
      induction i, lo using Nat.le_induction with
      | base => exact ⟨base, hbase, Iff.rfl⟩
      | succ i l ih =>
        have prev : Core d.1.length i 2 := by unfold Core at *; omega
        obtain ⟨q, g, e⟩ := ih prev
        obtain ⟨u, f⟩ := get _ _ h
        exact ⟨u, f, (east g prev f h).symm.trans e⟩
    refine ⟨t, ?_⟩
    intro i j h
    have lo := h.2.1
    induction j, lo using Nat.le_induction with
    | base => exact row i h
    | succ j l ih =>
      have prev : Core d.1.length i j := by unfold Core at *; omega
      obtain ⟨q, g, e⟩ := ih prev
      obtain ⟨u, f⟩ := get _ _ h
      exact ⟨u, f, (north g prev f h).symm.trans e⟩
  · exact ⟨False, fun i j h => (valid (by unfold Core at *; omega)).elim⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed
