/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

/-!
# Joining the ends of turns at bivalent junctures

An arc matching is followed across the two preimages of each bivalent juncture. Leaving a
boundary endpoint this way always reaches another endpoint. Reversing the route gives the inverse
matching. Components without endpoints do not contribute any boundary turns.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

variable {D : Type*} (arc join : Equiv.Perm D)

/-- Traverse an arc, continuing across a joined juncture only if it has a second occurrence. -/
public inductive TurnRoute : D → D → Prop
  | one (x : D) : TurnRoute x (arc x)
  | cons (x : D) {y : D} (h : join (arc x) ≠ arc x) (rest : TurnRoute (join (arc x)) y) :
      TurnRoute x y

variable {arc join}

private theorem TurnRoute.snoc {x y : D} (r : TurnRoute arc join x y) (h : join y ≠ y) :
    TurnRoute arc join x (arc (join y)) := by
  induction r with
  | one x => exact .cons _ h (.one _)
  | cons x hm _ ih => exact .cons _ hm (ih h)

/-- The reverse of a smoothed turn traverses exactly the same arcs in reverse order. -/
public theorem TurnRoute.reverse {x y : D} (r : TurnRoute arc join x y)
    (ha : Function.Involutive arc) (hj : Function.Involutive join) : TurnRoute arc join y x := by
  induction r with
  | one x => simpa only [ha x] using (TurnRoute.one (arc := arc) (join := join) (arc x))
  | cons x hm _ ih =>
    have h := ih.snoc (show join (join (arc x)) ≠ join (arc x) by rwa [hj, ne_comm])
    rwa [hj (arc x), ha x] at h

private theorem TurnRoute.unique_end {x y z : D} (r : TurnRoute arc join x y)
    (s : TurnRoute arc join x z) (hy : join y = y) (hz : join z = z) : y = z := by
  induction r generalizing z with
  | one x => cases s with
    | one => rfl
    | cons x hm => exact (hm hy).elim
  | cons x hm _ ih => cases s with
    | one => exact (hm hz).elim
    | cons _ _ rest => exact ih rest hy hz

private theorem return_route (x : D) (k : ℕ) (hk : 0 < k)
    (h : join (((join * arc) ^ k) x) = ((join * arc) ^ k) x) :
    ∃ y, TurnRoute arc join x y ∧ join y = y := by
  induction k generalizing x with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
    by_cases hx : join (arc x) = arc x
    · exact ⟨_, .one x, hx⟩
    rw [pow_succ, Equiv.Perm.mul_apply] at h
    cases k with
    | zero => exact (hx (join.injective (by simpa using h))).elim
    | succ k =>
      obtain ⟨y, hy, he⟩ := ih ((join * arc) x) (Nat.zero_lt_succ _) h
      exact ⟨y, .cons x hx hy, he⟩

/-- The turns induce an involution on precisely the unjoined endpoints. -/
public theorem exists_turn_involution [Finite D] (ha : Function.Involutive arc)
    (hj : Function.Involutive join) : ∃ m : Equiv.Perm {x // join x = x},
      Function.Involutive m ∧ ∀ x, TurnRoute arc join x.val (m x).val := by
  classical
  let p := join * arc
  have he (x : {x // join x = x}) : ∃ y : {y // join y = y}, TurnRoute arc join x.val y.val := by
    obtain ⟨y, hr, hy⟩ := return_route x.val (orderOf p) (orderOf_pos p) (by
      change join ((p ^ orderOf p) x.val) = (p ^ orderOf p) x.val
      simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply] using x.property)
    exact ⟨⟨y, hy⟩, hr⟩
  choose f hf using he
  have inv : Function.Involutive f := fun x ↦ Subtype.ext
    ((hf (f x)).unique_end ((hf x).reverse ha hj) (f (f x)).property x.property)
  exact ⟨inv.toPerm f, inv, hf⟩

/-- Arc endpoints have opposite colors; smoothing across a bivalent juncture preserves this
property when its two occurrences also have opposite colors. -/
public theorem TurnRoute.opposite {x y : D} (r : TurnRoute arc join x y) (c : D → Bool)
    (ha : ∀ d, c (arc d) ≠ c d) (hj : ∀ d, join d ≠ d → c (join d) ≠ c d) : c y ≠ c x := by
  induction r with
  | one x => exact ha x
  | cons x hm _ ih =>
    have eq (a b c : Bool) (h : a ≠ b) (k : c ≠ a) : c = b := by
      cases a <;> cases b <;> cases c <;> simp_all
    rwa [eq _ _ _ (ha x) (hj _ hm)] at ih

private def terminal (arc join : Equiv.Perm D) (t d : D) : Prop :=
  d = t ∨ TurnRoute arc join d t ∨ TurnRoute arc join (join d) t

private theorem terminal_arc (ha : Function.Involutive arc) (t d : D)
    (h : terminal arc join t d) : terminal arc join t (arc d) := by
  rcases h with rfl | r | r
  · refine Or.inr (Or.inl ?_)
    simpa only [ha d] using (TurnRoute.one (arc := arc) (join := join) (arc d))
  · cases r with
    | one => exact Or.inl rfl
    | cons _ _ rest => exact Or.inr (Or.inr rest)
  · by_cases hd : join d = d
    · rw [hd] at r
      cases r with
      | one => exact Or.inl rfl
      | cons _ _ rest => exact Or.inr (Or.inr rest)
    · exact Or.inr (Or.inl (.cons (arc d) (by rwa [ha d]) (by rwa [ha d])))

private theorem terminal_join (hj : Function.Involutive join) {t d : D} (ht : join t = t)
    (h : terminal arc join t d) : terminal arc join t (join d) := by
  rcases h with rfl | h | h
  · exact Or.inl ht
  · exact Or.inr (Or.inr (by rwa [hj d]))
  · exact Or.inr (Or.inl h)

/-- A component traversed by a boundary-to-boundary route contains no third terminal.
This holds for the undirected equivalence relation on occurrences, not just for the order in
which the route was traversed. Thus contracting only its arcs cannot merge two such pairs. -/
public theorem TurnRoute.only_terminals (ha : Function.Involutive arc)
    (hj : Function.Involutive join)
    {x y z : D} (r : TurnRoute arc join x y) (hx : join x = x) (hy : join y = y)
    (hz : join z = z) (conn : Relation.EqvGen (fun a b ↦ b = arc a ∨ b = join a) x z) :
    z = x ∨ z = y := by
  have preserve {a b : D} (h : Relation.EqvGen (fun a b ↦ b = arc a ∨ b = join a) a b) :
      terminal arc join z a ↔ terminal arc join z b := by
    induction h with
    | rel a b he =>
      rcases he with rfl | rfl
      · exact ⟨terminal_arc ha _ _, fun h ↦ ha a ▸ terminal_arc ha _ _ h⟩
      · exact ⟨terminal_join hj hz, fun h ↦ hj a ▸ terminal_join hj hz h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rcases (preserve conn).mpr (Or.inl rfl) with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (h.unique_end r hz hy)
  · rw [hx] at h
    exact Or.inr (h.unique_end r hz hy)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
