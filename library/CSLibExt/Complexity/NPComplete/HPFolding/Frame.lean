/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Initial
import Mathlib.Tactic

/-!
# The cap and frame portions of a drawing
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

variable {d : Data} {xs : List Visit}

theorem capDraw (d : Data) (a z : ℤ) (hz : (a = 0 ∧ z = -1) ∨ (a = edge d ∧ z = edge d + 1)) :
    Draw (Cell (edge d)) d.cap (0,a) (edge d,a)
      (fun x y => 0 ≤ x ∧ x ≤ edge d ∧ (y = a ∨ y = z)) := by
  let m := edge d
  change (a = 0 ∧ z = -1) ∨ (a = m ∧ z = m+1) at hz
  have hm : 4 ≤ m := by have := (dimensions d).minWidth; unfold m edge; omega
  have wet (u v : ℤ) (hu : 0 ≤ u) (hv : v ≤ m) (h : u ≤ v) :=
    horiz (y := a) h (Cell m) true (by unfold Cell; intros; simp only [true_iff]; omega)
  have dry (u : ℤ) : Draw (Cell m) [false,false] (u,z) (u+1,z) (Bar u (u+1) z) := by
    have t := horiz (a := u) (b := u+1) (y := z) (by omega) (Cell m) false
      (by unfold Cell; intros; simp only [Bool.false_eq_true, false_iff]; omega)
    rw [show (u+1-u+1).toNat = 2 by omega] at t
    exact t
  have l := (wet 0 0 le_rfl (by omega) le_rfl).join (dry 0)
    (by simp only [Step]; omega) (by unfold Bar; intros; omega)
  have c := l.join (wet 1 (m-1) (by omega) (by omega) (by omega))
    (by simp only [Step]; omega) (by unfold Merge Bar; intros; omega)
  have r := c.join (dry (m-1)) (by simp only [Step]; omega) (by unfold Merge Bar; intros; omega)
  have s := r.join (wet m m (by omega) le_rfl le_rfl) (by simp only [Step]; omega)
    (by unfold Merge Bar; intros; omega)
  rw [show (m-m+1).toNat = 1 by omega, show (m-1-1+1).toNat = d.width - 2 by
    unfold m edge; omega, show ((0:ℤ)-0+1).toNat = 1 by omega] at s
  have result := s.widen (S := fun x y => 0 ≤ x ∧ x ≤ m ∧ (y = a ∨ y = z))
    (by unfold Merge Bar; intros; omega)
  change Draw (Cell m) (([true] ++ [false,false] ++ List.replicate (d.width-2) true) ++
    [false,false,true]) (0,a) (m,a) _
  simpa only [show List.replicate 1 true = [true] by rfl, List.append_assoc, List.cons_append,
    List.nil_append] using result

def slab (d : Data) (xs : List Visit) (n : ℕ) : Area := fun x y =>
  x ≤ edge d + 1 ∧ y ≤ floorAt d xs n ∧ (y = 0 → x ≤ edge d) ∧
  (y = floorAt d xs n → x = edge d + 1) ∧
  ((initial d xs).free n y → x < -radius xs.length)

def bands (d : Data) (k : ℕ) :=
  d.body (((List.range k).reverse.flatMap fun b => [2,d.roof b]) ++ [2]) ++ [false,false] ++ d.cap

theorem ground (d : Data) (xs : List Visit) :
    Draw (Cell (edge d)) (bands d 0) (edge d+1,floorAt d xs 0) (edge d,0) (slab d xs 0) := by
  have hm : 4 ≤ edge d := by have := (dimensions d).minWidth; unfold edge; omega
  have fl : floorAt d xs 0 = 2 := by simp [floorAt]
  have start := bend (m := edge d) (x := edge d+1) (a := 2) (b := 1) (by omega) (by omega)
  have line := (straightRow d (a := 1) (by omega)).flip
  rw [Wet, List.reverse_replicate] at line
  have top := start.join line (by simp only [Step]; omega) (by unfold Bar; intros; omega)
  have endLine := top.join (bend (x := -1) (a := 1) (b := 0) (by omega) (by omega))
    (by simp [Step]) (by unfold Merge Bar; intros; omega)
  have p := endLine.join (capDraw d 0 (-1) (by omega)) (by simp [Step])
    (by unfold Merge Bar; intros; omega)
  have q := p.widen (S := slab d xs 0) (by
    intro x y h
    unfold Merge Bar at h
    unfold slab
    rw [fl]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rintro ⟨k,hk,-⟩; omega)
  rw [fl]
  simpa only [bands, Data.body, List.range_zero, List.reverse_nil, List.flatMap_nil,
    List.nil_append, List.flatMap_singleton, Dry, show List.replicate 2 false = [false,false]
      by rfl] using q

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
