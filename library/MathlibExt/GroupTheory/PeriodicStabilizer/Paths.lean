/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Boundary
import Mathlib.Tactic.Group

/-!
# Based loops with distinguished turns

A loop has a starting and a finishing turn of the same type, separated
by an odd list of interior turns. The two labels at an interior turn
record its contribution before and after a possible deletion. The two
readings advance the same colors along the loop. After the changes,
closing the loop gives a mosaic. Keeping the end turns separate permits
both concatenation and adjoining a conjugating edge.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open MulOpposite

variable {G C L : Type*} [Group G] [MulAction Gᵐᵒᵖ C] {U : Bool → Subgroup G}
  {R : Bool → G → List G → Prop} {v : Bool → C → L}
  {i k n : Bool} {p q z : C} {x y s : G} {m m' : List L}

/-- An interior turn records its type, outgoing color and two labels. -/
structure Turn (G C : Type*) where
  /-- Origin type. -/
  side : Bool
  /-- Outgoing color. -/
  color : C
  /-- Original label. -/
  old : G
  /-- Label after changing the distinguished turns. -/
  new : G

/-- The list of values at turns where the two labels differ, with
multiplicities and in traversal order. -/
def changes (v : Bool → C → L) (l : List (Turn G C)) : List L := by
  classical
  exact (l.filter fun d => d.old ≠ d.new).map fun d => v d.side d.color

/-- A list of turns traversed starting at a given type and color. Each step uses
an original label in the indicated subgroup, the old and new labels advance the
same color, and the type switches. -/
inductive Trip (U : Bool → Subgroup G) : Bool → C → List (Turn G C) → Bool → C → Prop
  | nil (i : Bool) (p : C) : Trip U i p [] i p
  | cons {i k : Bool} {p q : C} {x y : G} {l : List (Turn G C)}
      (hx : x ∈ U i) (e : op x • p = op y • p) (h : Trip U (!i) (op x • p) l k q) :
      Trip U i p (⟨i, op x • p, x, y⟩ :: l) k q

variable {l l' : List (Turn G C)}

/-- Concatenate two successive lists of turns at their common type and color. -/
theorem Trip.append (a : Trip U i p l k q) (b : Trip U k q l' n z) :
    Trip U i p (l ++ l') n z := by
  induction a with
  | nil => exact b
  | cons hx e _ ih => exact .cons hx e (ih b)

omit [Group G] [MulAction Gᵐᵒᵖ C] in
private theorem changes_join (l l' : List (Turn G C)) :
    changes v (l ++ ⟨i, p, x, x⟩ :: l') = changes v l ++ changes v l' := by
  classical
  simp [changes]

/-- A based loop spelling `s` before the changes, with list of changed
values `m`. The first and last labels belong to the base subgroup.
The modified reading acts trivially on every color and is a mosaic when
closed by combining the final and initial labels in that order. -/
def Loop (U : Bool → Subgroup G) (R : Bool → G → List G → Prop) (v : Bool → C → L)
    (i : Bool) (p : C) (s : G) (m : List L) : Prop :=
  ∃ (x y : G) (l : List (Turn G C)), x ∈ U i ∧ y ∈ U i ∧ l.length % 2 = 1 ∧
    Trip U (!i) (op x • p) l i (op y⁻¹ • p) ∧ changes v l = m ∧
    x * (l.map Turn.old).prod * y = s ∧
    (∀ q : C, op (l.map Turn.new).prod • (op x • q) = op y⁻¹ • q) ∧
    Mosaic R v i (y * x) (l.map Turn.new)

namespace Loop

/-- For values invariant under the subgroups, concatenate two loops with the same
base and color. Their original spellings multiply, and the changes occur in the
original order. -/
theorem mul (inv : Invariant U v) (h : Loop U R v i p x m) (k : Loop U R v i p y m') :
    Loop U R v i p (x * y) (m ++ m') := by
  obtain ⟨a, b, l, ha, hb, len, trip, ch, rfl, fix, tile⟩ := h
  obtain ⟨c, d, u, hc, hd, len', trip', ch', rfl, fix', tile'⟩ := k
  let e : Turn G C := ⟨i, op c • p, b * c, b * c⟩
  have col (q : C) : op (b * c) • op b⁻¹ • q = op c • q := by simp [mul_smul]
  refine ⟨a, d, l ++ e :: u, ha, hd, ?_, trip.append ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_cons]
    omega
  · have step := Trip.cons ((U _).mul_mem hb hc) (p := op b⁻¹ • p) rfl
      (show Trip U (!i) (op (b * c) • op b⁻¹ • p) u i (op d⁻¹ • p) by rw [col]; exact trip')
    rw [col] at step
    exact step
  · rw [show e = _ from rfl, changes_join, ch, ch']
  · simp [e, mul_assoc]
  · intro q
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, op_mul,
      mul_smul, e]
    rw [fix, ← mul_smul (op c), ← op_mul, col, fix']
  · simp only [e, List.map_append, List.map_cons]
    apply Mosaic.glue (by simpa using len) _ (inv i a ha) (inv i c hc) tile tile'
    intro q
    rw [op_mul, op_mul, mul_smul, mul_smul, fix, op_inv, inv_smul_smul]

/-- An unchanged identity bigon gives a loop with no changed turns. -/
theorem one (tile : R i 1 [1]) (U : Bool → Subgroup G) (v : Bool → C → L) (p : C) :
    Loop U R v i p 1 [] := by
  let e : Turn G C := ⟨!i, p, 1, 1⟩
  refine ⟨1, 1, [e], (U i).one_mem, (U i).one_mem, rfl, ?_, by simp [e, changes],
    by simp [e], by simp [e], .tile (by simpa [e])⟩
  have t := Trip.cons (U (!i)).one_mem (p := p) rfl (Trip.nil _ _)
  simpa [e] using t

/-- Assume subgroup invariance of values and an identity bigon at the old base
type. Add one conjugating edge with label in the new base subgroup to a loop. Its
inverse edge returns to the new base color, and the inner changes stay in place.
-/
theorem wrap (inv : Invariant U v) (tile : R (!i) 1 [1]) (hx : x ∈ U i)
    (h : Loop U R v (!i) (op x • p) s m) : Loop U R v i p (x * s * x⁻¹) m := by
  obtain ⟨a, b, l, ha, hb, len, trip, ch, rfl, fix, piece⟩ := h
  let q := op x • p
  let d : Turn G C := ⟨!i, op a • q, a, a⟩
  let e : Turn G C := ⟨!i, q, b, b⟩
  refine ⟨x, x⁻¹, d :: (l ++ [e]), hx, (U _).inv_mem hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · have end' := Trip.cons hb (p := op b⁻¹ • q) rfl (Trip.nil _ _)
    have end'' : Trip U (!i) (op b⁻¹ • q) [e] i q := by simpa [e] using end'
    rw [inv_inv]
    exact Trip.cons ha rfl (trip.append end'')
  · simpa [changes, d, e] using ch
  · simp [d, e, mul_assoc]
  · intro z
    simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, d, e, inv_inv, op_mul, mul_smul, fix]
    simp
  rw [inv_mul_cancel]
  simp only [List.map_cons, List.map_append, List.map_nil, d, e]
  apply Mosaic.turn
  rw [List.append_assoc]
  simpa using (Mosaic.glue (x := (1 : G)) (y := a) (z := b) (r := 1)
    (by simpa using len) (by
      intro z
      rw [op_mul, op_mul, mul_smul, mul_smul, fix, op_inv, inv_smul_smul])
    (inv _ _ ha) (inv _ _ (U _).one_mem) piece
    (show Mosaic R v (!i) (1 * 1) [1] from .tile (by simpa)))

/-- Given an identity bigon at the opposite type, replace a nonidentity subgroup
letter fixing the color by one. The resulting loop based at the opposite type has
one changed turn with the original type's value. -/
theorem pole (tile : R (!i) 1 [1]) (hx : x ∈ U i) (ne : x ≠ 1) (fix : op x • p = p)
    (v : Bool → C → L) : Loop U R v (!i) p x [v i p] := by
  let d : Turn G C := ⟨i, p, x, 1⟩
  refine ⟨1, 1, [d], (U _).one_mem, (U _).one_mem, rfl, ?_, by simp [d, changes, ne],
    by simp [d], by simp [d], .tile (by simpa [d])⟩
  have t := Trip.cons hx (y := 1) (p := p) (by simpa) (Trip.nil _ _)
  simpa [d, fix] using t

/-- For invariant values and identity bigons at both types, adjoining an edge with
identity turns permits changing the base type without changing the spelling, the
color or the changed values. -/
theorem rebase (inv : Invariant U v) (tile : ∀ k, R k 1 [1]) (h : Loop U R v i p s m)
    (k : Bool) : Loop U R v k p s m := by
  by_cases e : i = k
  · exact e ▸ h
  rw [Bool.eq_not_of_ne e] at h
  simpa using wrap (p := p) inv (tile (!k)) (U k).one_mem (by simpa using h)

end Loop

/-- Taking the identity twist makes the identity bigon an ordinary tile. -/
theorem Tile.identity {H : Type*} [Group H] {j : Bool → H →* G}
    {S : Bool → G → G → G → G → Prop} (i : Bool) : Tile j S i 1 [1] := by
  simpa using Tile.two (j := j) (S := S) i 1

end MathlibExt.GroupTheory.PeriodicStabilizer
