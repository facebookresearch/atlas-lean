/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Rules
public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Letters
import Mathlib.Tactic.Linarith

/-!
# Inventories and the terminal coordinate sets

Positions of a given kind carry a word of a fixed weight. `Certified` records
sums of prices satisfying `LinearTag` on the visible face and, when forced,
on its witness face. The two children can be counted separately even when
their tags are correlated.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset

noncomputable section

/-- An axis names one of the three faces x, y and z. -/
inductive Axis where
  | x | y | z
  deriving DecidableEq

/-- The visible face is z for `true` and y for `false`. -/
def visible (b : Bool) := if b then Axis.z else Axis.y

/-- Use y as witness for a z test with zero x weight and x otherwise. -/
def witnessAxis (w : Weights) (b : Bool) : Axis :=
  if b && w.x == 0 then .y else .x

/-- Read the weight at a specified axis. -/
def Weights.get (w : Weights) : Axis → ℕ
  | .x => w.x
  | .y => w.y
  | .z => w.z

/-- The weight of the visible face equals the corresponding label. -/
theorem Weights.get_visible (w : Weights) (b : Bool) : w.get (visible b) = w.label b := by
  cases b <;> rfl

/-- A forced test has a terminal weight triple with nonzero visible and witness weights. -/
theorem Weights.forced_spec {w : Weights} {b : Bool} (h : w.forced b = true) :
    w.terminal = true ∧ w.label b ≠ 0 ∧ w.get (witnessAxis w b) ≠ 0 := by
  cases b <;> simp only [forced, witnessAxis, terminal, label, Bool.false_eq_true,
    Bool.true_and, Bool.false_and, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at h ⊢
  · exact ⟨Or.inr h.1.1, h.2, h.1.2⟩
  · rcases h with ⟨z, ⟨x, y⟩ | ⟨y, x⟩⟩ <;> simp [x, y, z, get]

/-- Weight each integer price by the corresponding list entry and sum. -/
def totalOf (ws : List ℕ) (f : ℕ → ℤ) : ℤ :=
  ((ids ws).map fun i => ((ws[i]?.getD 0 : ℕ) : ℤ) * f i).sum

/-- The total equals the sum of count times price over the finite index type of the list. -/
theorem totalOf_sum (ws : List ℕ) (f : ℕ → ℤ) :
    totalOf ws f = ∑ i : Fin ws.length, (ws.get i : ℤ) * f i := by
  unfold totalOf
  rw [← sum_ids]
  exact sum_congr rfl fun i _ => by rw [List.getElem?_eq_getElem i.isLt]; rfl

/-- A tape assigns a block to each of `p.count * n` positions. -/
abbrev TapeOf (p : Profile) (n : ℕ) := Fin (p.count * n) → Block

/-- A certified tape has the prescribed face weight everywhere and the prescribed scaled
`LinearTag` totals when the face is visible or is the forced witness. -/
def Certified (p : Profile) (n : ℕ) (s : Axis) (w : TapeOf p n) : Prop :=
  (∀ i, weight p.level (w i) = p.weight.get s) ∧
    ∀ b : Bool, (s = visible b ∨ p.weight.forced b = true ∧ s = witnessAxis p.weight b) →
      ∀ f, LinearTag p.level (p.weight.label b) f →
        ∑ i, f (tag p.level (w i)) = (n : ℤ) * totalOf (p.hist b) f

/-- An inventory is a certified tape for one face of a profile. -/
abbrev Inventory (p : Profile) (n : ℕ) (s : Axis) := {w : TapeOf p n // Certified p n s w}

/-- Three inventories meet when their blocks link at every position. -/
def Meet {p : Profile} {n : ℕ} (x : Inventory p n .x) (y : Inventory p n .y)
    (z : Inventory p n .z) : Prop := ∀ i, link p.level (x.val i) (y.val i) (z.val i)

namespace Row

variable {r : Row}

/-- A terminal row passes the shape check and has a terminal source profile. -/
structure Terminal (r : Row) : Prop where
  shape : r.checkShape = true
  leaf : r.source.terminal = true

variable (hr : r.Terminal)

/-- A draw indexes the list of leaf counts. -/
abbrev Draw (r : Row) := Fin r.leafCounts.length
/-- The frequency of a draw is its leaf count. -/
abbrev freq (r : Row) := r.leafCounts.get
private abbrev gain (r : Row) (i : r.Draw) := (r.leafBounds[i.val]?).getD 0
/-- A draw selects a block class at the source level and first nonzero weight, defaulting to
weight zero. -/
abbrev Alphabet (r : Row) (i : r.Draw) := Class r.source.level r.source.weight.firstWeight i
/-- A packet is a marked deal using the row's leaf frequencies and class alphabets. -/
abbrev Packet (r : Row) (n : ℕ) := Marked r.freq n r.Alphabet

include hr

/-- A terminal row has no cards, its leaf counts sum to the source count, and its counts and
bounds match the mass list in length and pass the positive-count and discount tests. -/
theorem Terminal.spec :
    let p := r.source
    let m := masses p.level p.weight.firstWeight
    r.cards.isEmpty = true ∧ r.leafCounts.sum = p.count ∧ r.leafCounts.length = m.length ∧
    r.leafBounds.length = m.length ∧ ∀ i ∈ ids m, 0 < r.leafCounts[i]?.getD 0 ∧
      digits * r.leafCounts[i]?.getD 0 ≤ p.count * m[i]?.getD 0 *
        below (r.leafBounds[i]?.getD 0) rounds := by
  have a := hr.shape
  simp only [checkShape, hr.leaf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at a
  simpa only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    and_assoc] using a.2.2.2.2.2

/-- In a terminal row, draw frequencies sum to the source count. -/
theorem Terminal.mass : ∑ i, r.freq i = r.source.count := by
  simpa [freq] using (Fin.sum_univ_fun_getElem r.leafCounts id).trans (by simpa using hr.spec.2.1)

/-- A terminal row has level `k ≤ 2`, total weight `2^(k+1)` and at least one zero weight. -/
theorem Terminal.level : r.source.level ≤ 2 ∧ r.source.weight.total = 2 ^ (r.source.level + 1) ∧
    r.source.weight.terminal = true := by
  have a := shape_spec hr.shape
  have ht := hr.leaf
  simp only [Profile.terminal, Bool.and_eq_true, Bool.not_eq_true'] at ht
  refine ⟨?_, a.2.2.1.resolve_left (by simp [ht.1]), ht.2⟩
  have b := ht.1
  simp only [Profile.root, beq_eq_false_iff_ne] at b
  omega

private theorem Terminal.freq_bound (i : r.Draw) : 0 < r.freq i ∧ digits * r.freq i ≤
    r.source.count * Fintype.card (r.Alphabet i) * below (r.gain i) rounds := by
  have a := hr.level
  have hw : r.source.weight.firstWeight ≤ 2 ^ (r.source.level + 1) := by
    have t := a.2.1
    unfold Weights.total at t
    unfold Weights.firstWeight
    split_ifs <;> omega
  have h := hr.spec
  have hi : i.val < (masses r.source.level r.source.weight.firstWeight).length :=
    h.2.2.1 ▸ i.isLt
  unfold Alphabet
  rw [class_card a.1 hw hi]
  have e := h.2.2.2.2 i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem i.isLt] at e
  exact e

/-- Every draw of a terminal row has a nonempty alphabet. -/
theorem Terminal.size (i : r.Draw) : 0 < Fintype.card (r.Alphabet i) := by
  have h := hr.freq_bound i
  have pos : 0 < r.source.count * Fintype.card (r.Alphabet i) * below (r.gain i) rounds :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) h.1) h.2
  exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)

/-- For a terminal row and `k > 0`, the packet count at `k²` is positive and its logarithm is at
least `k² * r.volume / unitCost - errorBudget r.freq * k`. -/
theorem Terminal.packet_lower {k : ℕ} (hk : 0 < k) :
    0 < Fintype.card (r.Packet (k ^ 2)) ∧ (k : ℝ) ^ 2 * r.volume / unitCost ≤
      Real.log (Fintype.card (r.Packet (k ^ 2))) + errorBudget r.freq * k := by
  have e : r.volume = ∑ i, r.freq i * r.gain i := by
    unfold volume
    rw [← sum_ids]
    exact sum_congr rfl fun i _ => by rw [List.getElem?_eq_getElem i.isLt]; rfl
  have me : Fintype.card (r.Packet (k ^ 2)) = (deals r.freq (k ^ 2)).card *
      ∏ i, Fintype.card (r.Alphabet i) ^ (r.freq i * k ^ 2) :=
    marked_count r.freq (k ^ 2) r.Alphabet
  rw [e, me]
  exact inventory_rate r.freq r.Alphabet r.gain (fun i => (hr.freq_bound i).1)
    (shape_spec hr.shape).1 hr.mass hr.size hk (fun i => (hr.freq_bound i).2)

end Row
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
