/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Rates
import Mathlib.Tactic.Linarith

/-!
# Bounds on competitors in one round

The first family has to include every unwanted joint distribution. Its weight
factors through the three marginals. On the other two faces it suffices to count
competing assignments against the observed word; the two tests run in order.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network

open Finset

noncomputable section

/-- A code assigns a card index of the appropriate row to every place. -/
abbrev Code (D : Network) (n : ℕ) := (j : D.Places n) → (D.row j.1).Atom
/-- A labelling assigns a natural number to each place. -/
abbrev Labels (D : Network) (n : ℕ) := D.Places n → ℕ

variable {D : Network} {n : ℕ}

/-- Read the dealt card index at each place of a deck. -/
def write (d : D.Deck n) : D.Code n := fun j => (d j.1).val j.2

/-- The code of a deck determines the deck. -/
theorem write_inj : Function.Injective (write (D := D) (n := n)) := by
  intro x y h
  exact funext fun g => Subtype.ext (funext fun j => congrFun h ⟨g, j⟩)

/-- Read the specified face weight of the coded card at each place. -/
def col (a : Axis) (c : D.Code n) : D.Labels n := fun j =>
  ((D.row j.1).weights (c j)).get a

/-- This is the x column of the deck's code. -/
def X (d : D.Deck n) := col .x (write d)
/-- This is the y column of the deck's code. -/
def Y (d : D.Deck n) := col .y (write d)
/-- This is the z column of the deck's code. -/
def Z (d : D.Deck n) := col .z (write d)

/-- Codes with the same x, y and z columns are equal. -/
theorem code_eq {c e : D.Code n} (hx : col .x c = col .x e) (hy : col .y c = col .y e)
    (hz : col .z c = col .z e) : c = e := by
  funext j
  apply (D.active j.1).injective
  have ext {x y : Weights} (h : x.get .x = y.get .x) (g : x.get .y = y.get .y)
      (k : x.get .z = y.get .z) : x = y := by cases x; cases y; congr
  exact ext (congrFun hx j) (congrFun hy j) (congrFun hz j)

/-- At each place the three code labels sum to two raised to the row's source level. -/
theorem code_degree (c : D.Code n) (j : D.Places n) :
    col .x c j + col .y c j + col .z c j = 2 ^ (D.row j.1).source.level :=
  ((D.active j.1).card (c j)).2.2.2.1

/-- For matched inputs, a single code realises the x, y and z columns of the respective decks. -/
theorem common_label {a b c : D.Deck n} {x : D.Values n .x} {y : D.Values n .y}
    {z : D.Values n .z} (h : matched a b c x y z) :
    ∃ e : D.Code n, col .x e = X a ∧ col .y e = Y b ∧ col .z e = Z c := by
  have one (j : D.Places n) : ∃ i : (D.row j.1).Atom,
      (D.row j.1).weights i = ⟨X a j, Y b j, Z c j⟩ := by
    let g := j.1
    have ht := D.active g
    apply ht.full
    have eq := link_weight ht.child_level (ht.focus_link (h j.1 j.2) false)
    unfold paint at eq
    rw [ht.focus_weight, ht.focus_weight, ht.focus_weight, ht.parent] at eq
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr eq, ?_⟩
    cases hr : (D.row g).source.root
    · have hx := ht.weight_eq (write a j) hr
      have hy := ht.weight_eq (write b j) hr
      have hz := ht.weight_eq (write c j) hr
      have ex : X a j = ((D.row g).weights (write a j)).x := rfl
      have ey : Y b j = ((D.row g).weights (write b j)).y := rfl
      have ez : Z c j = ((D.row g).weights (write c j)).z := rfl
      simp only [ex, ey, ez, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.le.intro hx.1, Nat.le.intro hy.2.1⟩, Nat.le.intro hz.2.2⟩
    · rfl
  choose e he using one
  refine ⟨e, ?_, ?_, ?_⟩ <;> funext j <;> unfold col <;> rw [he] <;> rfl

private def xCharge (D : Network) (n : ℕ) (j : D.Places n) (i : (D.row j.1).Atom) :=
  (D.row j.1).first ((D.row j.1).weights i)

/-- The cost allowance for `n` repetitions is `n * costCeiling / unitCost`. -/
def allowance (n : ℕ) := (n : ℝ) * costCeiling / unitCost

private theorem linearSum (r : Row) (d : r.Hand n) (p : ℕ → ℤ) (s : Axis) :
    ∑ j, p (((r.weights (d.val j)).get s)) =
      ∑ i, (r.copies i * n : ℕ) • p ((r.weights i).get s) :=
  d.sum fun i => p ((r.weights i).get s)

private theorem xCharge_sum {e : D.Code n} {a b c : D.Deck n}
    (hx : col .x e = X a) (hy : col .y e = Y b) (hz : col .z e = Z c) :
    ∑ j, D.xCharge n j (e j) = (n : ℤ) * ∑ g, (D.row g).totalX := by
  rw [Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  let px (j : ℕ) := (D.row g).xCost.1[j]?.getD 0
  let py (j : ℕ) := (D.row g).xCost.2.1[j]?.getD 0
  let pz (j : ℕ) := (D.row g).xCost.2.2[j]?.getD 0
  let r := D.row g
  change ∑ j : r.Slots n, (px (col .x e ⟨g, j⟩) + py (col .y e ⟨g, j⟩) +
      pz (col .z e ⟨g, j⟩)) = _
  rw [hx, hy, hz, sum_add_distrib, sum_add_distrib]
  change (∑ j, px ((r.weights ((a g).val j)).get .x)) +
    (∑ j, py ((r.weights ((b g).val j)).get .y)) +
    (∑ j, pz ((r.weights ((c g).val j)).get .z)) = _
  rw [linearSum, linearSum, linearSum, ← sum_add_distrib, ← sum_add_distrib,
    Row.totalX, ← Fin.sum_univ_fun_getElem, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [nsmul_eq_mul, Nat.cast_mul, Row.copies, Row.weights, Row.entry, Row.first,
    List.get_eq_getElem, Weights.get, px, py, pz]
  ring

open scoped Classical in
/-- List codes other than the deck's own with the same x column and with y and z columns each
realised by some deck. -/
def leftList (a : D.Deck n) : Finset (D.Code n) := univ.filter fun e =>
  col .x e = X a ∧ e ≠ write a ∧ (∃ b, col .y e = Y b) ∧ (∃ c, col .z e = Z c)

/-- The left list of any deck has size at most `exp (allowance n)`. -/
theorem left_bound (a : D.Deck n) : ((leftList a).card : ℝ) ≤ Real.exp (allowance n) := by
  classical
  refine cost_bound (leftList a) (fun e => e) (fun _ _ _ _ h => h)
    (fun j i => ((D.row j.1).weights i).x == X a j) (D.xCharge n) _ ?_ ?_ ?_
  · intro j
    have h := (D.active j.1).child_bound (write a j) .x
    rw [(D.active j.1).parent] at h
    exact (D.active j.1).first_sum _ h
  · intro e he j
    exact beq_iff_eq.mpr (congrFun (mem_filter.mp he).2.1 j)
  · intro e he
    obtain ⟨_, hx, _, ⟨b, hy⟩, c, hz⟩ := mem_filter.mp he
    rw [xCharge_sum hx hy hz, Int.cast_mul, Int.cast_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast D.sums.2.1)
      (by positivity)) (by positivity)

/-- Charge a candidate card for the side tags observed in a deck's painted block at a place. -/
def sideCharge (b : Bool) (d : D.Deck n) (v : D.Values n (visible b)) (j : D.Places n)
    (i : (D.row j.1).Atom) := (D.row j.1).readCost b i (paint d v j.1 j.2)

open scoped Classical in
/-- List alternative codes with the same visible column and total charge equal to `n` times the
sum of the corresponding active row costs. -/
def sideList (b : Bool) (d : D.Deck n) (v : D.Values n (visible b)) : Finset (D.Code n) :=
  univ.filter fun e => col (visible b) e = col (visible b) (write d) ∧ e ≠ write d ∧
    (∑ j, sideCharge b d v j (e j)) = (n : ℤ) * ∑ g, (D.row g).totalSide b

/-- For either visible face, any deck and its face inputs give a side list of size at most
`exp (allowance n)`. -/
theorem side_bound (b : Bool) (d : D.Deck n) (v : D.Values n (visible b)) :
    ((sideList b d v).card : ℝ) ≤ Real.exp (allowance n) := by
  classical
  refine cost_bound (sideList b d v) (fun e => e) (fun _ _ _ _ h => h)
    (fun j i => ((D.row j.1).weights i).label b == ((D.row j.1).weights (write d j)).label b)
    (sideCharge b d v) _ ?_ ?_ ?_
  · exact fun j => (D.active j.1).read_sum _ (d _) (v _) _
  · intro e he j
    have eq := congrFun (mem_filter.mp he).2.1 j
    simp only [col, Weights.get_visible] at eq
    exact beq_iff_eq.mpr eq
  · intro e he
    rw [(mem_filter.mp he).2.2.2, Int.cast_mul, Int.cast_natCast]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast D.sums.2.2 b)
      (by positivity)) (by positivity)

/-- For matched inputs and a code realising their respective columns, either the code lies in the
first deck's left list, the first deck's code lies in the second's y or third's z list, or all
decks agree. -/
theorem cross_conflicts {a b c : D.Deck n} {x : D.Values n .x} {y : D.Values n .y}
    {z : D.Values n .z} (h : matched a b c x y z)
    {e : D.Code n} (hx : col .x e = X a) (hy : col .y e = Y b) (hz : col .z e = Z c) :
    e ∈ leftList a ∨ write a ∈ sideList false b y ∨ write a ∈ sideList true c z ∨
      a = b ∧ b = c := by
  classical
  by_cases he : e = write a
  · subst e
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hac⟩))
      right; right; left
      refine mem_filter.mpr ⟨mem_univ _, hz, fun h => hac (write_inj h), ?_⟩
      rw [Fintype.sum_sigma, mul_sum]
      exact sum_congr rfl fun g _ => (D.active g).crossZ (a g) (c g) (x g) (y g) (z g)
        (fun j => congrFun hz ⟨g, j⟩) (h g)
    right; left
    refine mem_filter.mpr ⟨mem_univ _, hy, fun h => hab (write_inj h), ?_⟩
    rw [Fintype.sum_sigma, mul_sum]
    exact sum_congr rfl fun g _ => (D.active g).crossY (a g) (b g) (c g) (x g) (y g) (z g)
      (fun j => congrFun hy ⟨g, j⟩) (fun j => congrFun hz ⟨g, j⟩) (h g)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hx, he, ⟨b, hy⟩, c, hz⟩)

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network
