/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Inventory
import Mathlib.Tactic.Linarith

/-!
# Splitting and assembling the inventory of a row

The right child is read from the second part of the corresponding mirror card's
inventory. This permutation is the same on the three faces. The deal itself permutes
whole slots, leaving each pair of children together.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Row

open Finset

noncomputable section

variable {r : Row} {n : ℕ} {s : Axis}

/-- A row input supplies an inventory on the chosen axis for every card's child. -/
abbrev Input (r : Row) (n : ℕ) (s : Axis) := ∀ i, Inventory (r.entry i).child n s

/-- A grid assigns a block to each slot of a row. -/
abbrev Grid (r : Row) (n : ℕ) := r.Slots n → Block

/-- A side indexes one of the source profile's branches. -/
abbrev Side (r : Row) := Fin r.source.fan

/-- The front is the first branch of the row. -/
def front (r : Row) : r.Side := ⟨0, by unfold Profile.fan; split <;> decide⟩

/-- The rear is the last branch, which coincides with the front at the root. -/
def rear (r : Row) : r.Side := ⟨r.source.fan - 1, by unfold Profile.fan; split <;> decide⟩

private theorem wings {R : Type} [AddCommMonoid R] (f : r.Side → R) :
    ∑ i, f i = f (front r) + (if r.source.root then 0 else f (rear r)) := by
  have aux (a : Bool) (g : Fin (if a then 1 else 2) → R) :
      ∑ i, g i = g ⟨0, by split <;> decide⟩ +
        (if a then 0 else g ⟨(if a then 1 else 2) - 1, by split <;> decide⟩) := by
    cases a
    · exact Fin.sum_univ_two g
    · simp
  exact aux r.source.root f

private theorem wings_all (f : r.Side → Prop) :
    (∀ i, f i) ↔ f (front r) ∧ (r.source.root = false → f (rear r)) := by
  constructor
  · exact fun h => ⟨h _, fun _ => h _⟩
  · rintro ⟨a, b⟩ i
    by_cases he : i = front r
    · rwa [he]
    have hi := i.isLt
    have ne : i.val ≠ 0 := fun eq => he (Fin.ext eq)
    have h2 : r.source.root = false := by
      unfold Profile.fan at hi
      split at hi <;> simp_all only [Bool.not_eq_true]
      omega
    have eq : i = rear r := by
      apply Fin.ext
      simp [rear, Profile.fan, h2] at hi ⊢
      omega
    exact eq.symm ▸ b h2

variable (h : r.Admissible)

include h in
/-- In an admissible non-root row, the mirror index is valid and its card has equal multiplicity
and complementary weights summing componentwise to the source. -/
theorem Admissible.mirror_data (i : r.Atom) (hr : r.source.root = false) :
    (r.entry i).mirror < r.cards.length ∧
    (r.partner (r.entry i)).weight = r.source.weight.complement (r.weights i) ∧
    (r.partner (r.entry i)).count = r.copies i ∧
    (r.weights i).x + (r.partner (r.entry i)).weight.x = r.source.weight.x ∧
    (r.weights i).y + (r.partner (r.entry i)).weight.y = r.source.weight.y ∧
    (r.weights i).z + (r.partner (r.entry i)).weight.z = r.source.weight.z := by
  exact ((h.card i).2.2.2.2.2.1).resolve_left (by simp [hr])

/-- In an admissible row, take the mirror index off the root and the original index at the root. -/
def Admissible.other (h : r.Admissible) (i : r.Atom) : r.Atom :=
  if hr : r.source.root = false then ⟨(r.entry i).mirror, (h.mirror_data i hr).1⟩ else i

include h

/-- In an admissible non-root row, indexing by `other` retrieves the mirror card. -/
theorem Admissible.partner_eq (i : r.Atom) (hr : r.source.root = false) :
    r.entry (h.other i) = r.partner (r.entry i) := by
  rw [other, dite_eq_left hr, partner, List.getElem?_eq_getElem (h.mirror_data i hr).1]
  rfl

/-- Taking the other index in an admissible row preserves multiplicity. -/
theorem Admissible.copies_eq (i : r.Atom) : r.copies (h.other i) = r.copies i := by
  by_cases hr : r.source.root = false
  · unfold copies
    rw [h.partner_eq i hr]
    exact (h.mirror_data i hr).2.2.1
  · rw [other, dite_eq_right hr]

/-- In an admissible non-root row, paired card weights sum componentwise to the source weights. -/
theorem Admissible.weight_eq (i : r.Atom) (hr : r.source.root = false) :
    (r.weights i).x + (r.weights (h.other i)).x = r.source.weight.x ∧
    (r.weights i).y + (r.weights (h.other i)).y = r.source.weight.y ∧
    (r.weights i).z + (r.weights (h.other i)).z = r.source.weight.z := by
  unfold weights
  rw [h.partner_eq i hr]
  exact (h.mirror_data i hr).2.2.2

/-- Taking the other index twice in an admissible row returns the original index. -/
theorem Admissible.other_other (i : r.Atom) : h.other (h.other i) = i := by
  by_cases hr : r.source.root = false
  · apply h.injective
    have a := h.weight_eq i hr
    have b := h.weight_eq (h.other i) hr
    have ext {v w : Weights} (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
      cases v; cases w; congr
    exact ext (by omega) (by omega) (by omega)
  · simp only [other, dite_eq_right hr]

omit h in
/-- Permute the slots of an admissible row by pairing cards and retaining copy indices. -/
def Admissible.swap (h : r.Admissible) (n : ℕ) : Equiv.Perm (r.Slots n) :=
  Equiv.sigmaCongr (⟨h.other, h.other, h.other_other, h.other_other⟩ : r.Atom ≃ r.Atom)
    fun i => finCongr (congrArg (· * n) (h.copies_eq i).symm)

/-- In an admissible row, swapping a slot replaces its card index by the other index. -/
theorem Admissible.swap_fst (j : r.Slots n) : (h.swap n j).1 = h.other j.1 := rfl

omit h in
/-- For a card of an admissible row, identify branch and copy indices with child positions. -/
def Admissible.slice (h : r.Admissible) (i : r.Atom) (n : ℕ) :
    r.Side × Fin (r.copies i * n) ≃ Fin ((r.entry i).child.count * n) :=
  finProdFinEquiv.trans (finCongr (by rw [(h.card i).2.2.1, mul_assoc]))

omit h in
/-- Read a block from the selected side of an admissible row's input at a slot. -/
def Admissible.get (h : r.Admissible) (v : r.Input n s) (j : r.Slots n) (u : r.Side) :=
  (v j.1).val (h.slice j.1 n (u, j.2))

omit h in
/-- In an admissible row, take the front block at the root and otherwise combine it with the
swapped rear block. -/
def Admissible.paint (h : r.Admissible) (v : r.Input n s) (j : r.Slots n) : Block :=
  if r.source.root then h.get v j (front r)
  else combine r.source.childLevel (h.get v j (front r)) (h.get v (h.swap n j) (rear r))

omit h in
/-- For an admissible row, arrange the painted blocks in the order of a hand. -/
def Admissible.spread (h : r.Admissible) (d : r.Hand n) (v : r.Input n s) : r.Grid n :=
  h.paint v ∘ d.order

/-- In an admissible row, each block read at a slot has the card's weight on the selected face at
child level. -/
theorem Admissible.get_weight (v : r.Input n s) (j : r.Slots n) (u : r.Side) :
    weight r.source.childLevel (h.get v j u) = (r.weights j.1).get s := by
  rw [← (h.card j.1).2.1]
  exact (v j.1).property.1 _

/-- The child level of an admissible non-root row is less than two. -/
theorem Admissible.depth_lt (hr : r.source.root = false) : r.source.childLevel < 2 := by
  have ht := (shape_spec h.shape).2.1
  simp only [Profile.root, beq_eq_false_iff_ne] at hr
  unfold Profile.childLevel
  omega

/-- The source level of an admissible row is one more than its child level. -/
theorem Admissible.parent : r.source.childLevel + 1 = r.source.level :=
  Nat.sub_add_cancel h.spec.1

/-- In an admissible non-root row, every spread block has the source weight for its face. -/
theorem Admissible.weight_spread (hr : r.source.root = false) (v : r.Input n s) (d : r.Hand n)
    (j : r.Slots n) : weight r.source.level (h.spread d v j) = r.source.weight.get s := by
  unfold spread paint
  rw [Function.comp_apply, ite_eq_right (by simp [hr]), ← h.parent, combine_weight (h.depth_lt hr),
    h.get_weight, h.get_weight, h.swap_fst]
  have a := h.weight_eq (d.order j).1 hr
  cases s
  · exact a.1
  · exact a.2.1
  · exact a.2.2

/-- For an admissible row and values in an additive commutative monoid, summing front and swapped
rear contributions, omitting the rear at the root, counts every input position once. -/
theorem Admissible.grid_sum {R : Type} [AddCommMonoid R] (v : r.Input n s)
    (f : r.Atom → Block → R) :
    (∑ j : r.Slots n, (f j.1 (h.get v j (front r)) + (if r.source.root then 0 else
      f (h.swap n j).1 (h.get v (h.swap n j) (rear r))))) =
        ∑ i, ∑ k, f i ((v i).val k) := by
  rw [sum_add_distrib]
  have sec : (∑ j : r.Slots n, (if r.source.root then (0 : R) else
      f (h.swap n j).1 (h.get v (h.swap n j) (rear r)))) =
      ∑ j : r.Slots n, (if r.source.root then (0 : R) else f j.1 (h.get v j (rear r))) :=
    Equiv.sum_comp (h.swap n) (fun j =>
      if r.source.root then (0 : R) else f j.1 (h.get v j (rear r)))
  rw [sec, ← sum_add_distrib, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← (h.slice i n).sum_comp, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun j _ => (wings (r := r)
    (fun b => f i ((v i).val (h.slice i n (b, j))))).symm

/-- With one hand for all faces of an admissible row, the spread grids link everywhere exactly
when the three inventories meet at each card. -/
theorem Admissible.spread_link (d : r.Hand n) (x : r.Input n .x) (y : r.Input n .y)
    (z : r.Input n .z) :
    (∀ j, link r.source.level (h.spread d x j) (h.spread d y j) (h.spread d z j)) ↔
      ∀ i, Meet (x i) (y i) (z i) := by
  let l (j : r.Slots n) (b : r.Side) := link r.source.childLevel (h.get x j b)
    (h.get y j b) (h.get z j b)
  have both : (∀ j b, l j b) ↔ ∀ i, Meet (x i) (y i) (z i) := by
    constructor
    · intro a i j
      obtain ⟨⟨b, k⟩, rfl⟩ := (h.slice i n).surjective j
      unfold l at a
      have ht := a ⟨i, k⟩ b
      rw [← (h.card i).2.1] at ht
      exact ht
    · intro a j b
      unfold l
      rw [← (h.card j.1).2.1]
      exact a j.1 _
  rw [← both]
  have each (j : r.Slots n) :
      link r.source.level (h.paint x j) (h.paint y j) (h.paint z j) ↔
        l j (front r) ∧ (r.source.root = false → l (h.swap n j) (rear r)) := by
    cases hr : r.source.root
    · simp only [paint, hr, Bool.false_eq_true, ↓reduceIte, true_implies, ← h.parent,
        combine_link (h.depth_lt hr)]
      exact Iff.rfl
    · have h3 : r.source.level = 3 := beq_iff_eq.mp hr
      have ht : r.source.childLevel = 2 := by simp [Profile.childLevel, h3]
      simp only [paint, hr, ↓reduceIte, Bool.true_eq_false, false_implies, and_true, l, h3, ht]
      exact Iff.rfl
  simp only [spread, Function.comp_apply, each]
  constructor
  · intro a j
    have b (p : r.Slots n) : l p (front r) ∧ (r.source.root = false → l (h.swap n p) (rear r)) := by
      obtain ⟨q, rfl⟩ := d.order.surjective p
      exact a q
    exact (wings_all (r := r) (l j)).mpr ⟨(b j).1, fun hr => by
      simpa using (b ((h.swap n).symm j)).2 hr⟩
  · exact fun a j => ⟨a _ _, fun _ => a _ _⟩

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Row
