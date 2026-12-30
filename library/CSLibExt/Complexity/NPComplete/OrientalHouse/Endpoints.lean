/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Drawing

/-!
# The rule at a vertex without reference to a cyclic order

Read a port by the point of the vertex and the other endpoint of its
segment. These two keys determine the port. At a gate there is just one
true incident port, and at a signal all incident values coincide. These
are exactly the rotation equations for the three possible arities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing

variable {E : Type} (D : Drawing E)

/-- Destination of the segment incident at this end. -/
def tip (x : E × Bool) := D.point (Signed.other x)

theorem key_inj {x y : E × Bool} (hp : D.point x = D.point y) (ht : D.tip x = D.tip y) :
    x = y := by
  apply D.unique hp
  apply Fin.ext
  change Tile.heading (D.point x) (D.tip x) = Tile.heading (D.point y) (D.tip y)
  rw [hp, ht]

/-- Rule at a point, expressed only in terms of its incident ends. -/
def AtPoint (v : E × Bool → Bool) (p : Point) : Prop :=
  if D.gate p then ∃! x, D.point x = p ∧ v x = true
  else ∀ x y, D.point x = p → D.point y = p → v x = v y

variable [DecidableEq E]

private theorem one_iff (v : E × Bool → Bool) (x : E × Bool) :
    (∃! y, D.point y = D.point x ∧ v y = true) ↔
      if D.next x = x then v x = true else if D.next (D.next x) = x then v x ≠ v (D.next x)
      else Logic.One (v x) (v (D.next x)) (v (D.next (D.next x))) := by
  have a := (D.geometry x).1
  have b := (D.geometry (D.next x)).1.trans a
  have enum (y) : D.point y = D.point x ↔ y = x ∨ y = D.next x ∨ y = D.next (D.next x) := by
    refine ⟨fun h => D.all_ends h.symm, ?_⟩
    rintro (rfl | rfl | rfl)
    · rfl
    · exact a
    · exact b
  simp only [enum, ExistsUnique, or_and_right, forall_and, or_imp, and_imp, forall_eq,
    exists_or, exists_eq_left, and_assoc]
  by_cases h : D.next x = x
  · simp [h]
  rw [ite_eq_right h]
  by_cases k : D.next (D.next x) = x
  · rw [ite_eq_left k]
    cases a₁ : v x <;> cases v (D.next x) <;> simp [k, a₁, h, Ne.symm h]
  have ne : D.next (D.next x) ≠ D.next x := fun e => h (D.circuit.rot.injective e)
  rw [ite_eq_right k]
  have one : ∀ p q r : Bool, Logic.One p q r ↔
      (p ∧ ¬q ∧ ¬r) ∨ (¬p ∧ q ∧ ¬r) ∨ (¬p ∧ ¬q ∧ r) := by
    unfold Logic.One
    decide
  rw [one]
  grind

/-- Testing the rotation equation at all ports of a point is equivalent
to testing the single condition there. -/
theorem point_iff (v : E × Bool → Bool) (x : E × Bool) :
    D.AtPoint v (D.point x) ↔ ∀ y, D.point y = D.point x → D.circuit.Rule v y := by
  have step (y : E × Bool) : D.circuit.Rule v y ↔
      if D.gate (D.point y) then ∃! z, D.point z = D.point y ∧ v z = true
      else v (D.next y) = v y := by
    rw [D.one_iff]
    rfl
  simp only [step, AtPoint]
  split
  · next g =>
    constructor
    · intro rule y h
      rwa [h, ite_eq_left g]
    exact fun h => by simpa only [g, ite_true] using h _ rfl
  next g =>
    constructor
    · intro same y hy
      rw [hy, ite_eq_right g]
      exact same _ _ ((D.geometry y).1.trans hy) hy
    intro all y z hy hz
    have move (a : E × Bool) (ha : D.point a = D.point x) : v (D.next a) = v a := by
      have h := all a ha
      rwa [ha, ite_eq_right g] at h
    rcases D.all_ends (hy.trans hz.symm) with rfl | rfl | rfl
    · rfl
    · exact (move y hy).symm
    · exact ((move _ ((D.geometry y).1.trans hy)).trans (move y hy)).symm

omit [DecidableEq E] in
/-- Every valuation is the reading of a geometric coloring of the two
ends of each incident segment. -/
theorem encode (v : E × Bool → Bool) :
    ∃ a : Point → Point → Bool, ∀ x, a (D.point x) (D.tip x) = v x := by
  let f (x) := (D.point x, D.tip x)
  have inj : Function.Injective f := fun _ _ h => D.key_inj (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact ⟨fun p q => Function.extend f v (fun _ => false) (p, q), inj.extend_apply v _⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing
