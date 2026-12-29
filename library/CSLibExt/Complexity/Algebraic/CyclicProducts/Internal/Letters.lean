/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Tables
public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsLeGallUrrutia2018Lower
public import CSLibExt.Complexity.Algebraic.StothersDavieBound.Rating

/-!
# Letter tests and the two-child tag identity

Use four places throughout, replacing any unused suffix with zero. At fixed level
and weight, tags classify weight patterns up to swapping halves recursively.
For two weight-two pairs, `LinearTag` makes twice the parent price equal to
the sum of the two diagonal prices.
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open DualMatrixMultiplicationBoundsWanted.LeGallUrrutia (Linked Accept)
open LaserMethod (cwWeight cwReverse)

/-- A digit is an integer from zero through six. -/
abbrev Digit := Fin 7
/-- A block consists of two ordered pairs of digits. -/
abbrev Block := (Digit × Digit) × Digit × Digit

/-- The weight of a digit pair is the sum of its two coordinate weights. -/
def pairWeight (p : Digit × Digit) : ℕ := cwWeight p.1 + cwWeight p.2

/-- The pair tag is one if both coordinate weights are one and zero otherwise. -/
def subtag (p : Digit × Digit) : ℕ := if cwWeight p.1 = 1 ∧ cwWeight p.2 = 1 then 1 else 0

/-- Compute the four-place tag from the pair weights and subtags. -/
def tag4 (a b i j : ℕ) : ℕ :=
  if a == 2 && b == 2 then 2 + i + j
  else if a == 1 && b == 1 || a == 3 && b == 3 then 2
  else if a == 1 && b == 3 || a == 3 && b == 1 then 1
  else if a == 2 then if b == 1 || b == 3 then 1 + i else i
  else if b == 2 then if a == 1 || a == 3 then 1 + j else j
  else 0

/-- Sum the coordinate weights of the first digit at level zero, the first pair at level one
and the whole block thereafter. -/
def weight (k : ℕ) (x : Block) : ℕ := match k with
  | 0 => cwWeight x.1.1
  | 1 => pairWeight x.1
  | _ => pairWeight x.1 + pairWeight x.2

/-- Select the trivial, pair or four-place tag according to the level. -/
def tag (k : ℕ) (x : Block) : ℕ := match k with
  | 0 => 0
  | 1 => subtag x.1
  | _ => tag4 (pairWeight x.1) (pairWeight x.2) (subtag x.1) (subtag x.2)

/-- Replace every digit by its opposite. -/
def bar (x : Block) : Block :=
  ((cwReverse x.1.1, cwReverse x.1.2), cwReverse x.2.1, cwReverse x.2.2)

/-- Keep the first digit at level zero, the first pair at level one and all digits thereafter,
zeroing the rest. -/
def clear (k : ℕ) (x : Block) : Block := match k with
  | 0 => ((x.1.1, 0), 0, 0)
  | 1 => (x.1, 0, 0)
  | _ => x

/-- Take opposites and clear the unused places. -/
def dual (k : ℕ) (x : Block) := clear k (bar x)

/-- Require accepted digits at every position used by the level. -/
def link (k : ℕ) (x y z : Block) : Prop := match k with
  | 0 => Accept x.1.1 y.1.1 z.1.1
  | 1 => Linked x.1 y.1 z.1
  | _ => Linked x.1 y.1 z.1 ∧ Linked x.2 y.2 z.2

/-- Take the left child by clearing the unused places at level `k`. -/
def lhs (k : ℕ) (x : Block) : Block := clear k x

/-- Move the second digit at level zero, or the second pair otherwise, to the front and zero the
rest. -/
def rhs (k : ℕ) (x : Block) : Block := if k = 0 then ((x.1.2, 0), 0, 0) else (x.2, 0, 0)

/-- Join the first digits at level zero, padding with zeros, or the first pairs otherwise. -/
def combine (k : ℕ) (x y : Block) : Block :=
  if k = 0 then ((x.1.1, y.1.1), 0, 0) else (x.1, y.1)

/-- A class consists of cleared blocks of the specified level, weight and tag. -/
def Class (k j i : ℕ) := {x : Block // clear k x = x ∧ weight k x = j ∧ tag k x = i}

deriving instance Fintype for Class

private theorem digit_rules : ∀ a : Digit, cwWeight a ≤ 2 ∧ (cwWeight a = 0 ↔ a = 0) ∧
    cwReverse (cwReverse a) = a ∧ cwWeight a + cwWeight (cwReverse a) = 2 := by decide +kernel

private theorem letter_sum :
    ∀ x y z : Digit, Accept x y z → cwWeight x + cwWeight y + cwWeight z = 2 := by
  unfold Accept
  decide +kernel

private theorem letter_forced :
    ∀ x y z : Digit, Accept x y z → cwWeight x = 0 → y = cwReverse z := by
  unfold Accept
  decide +kernel

/-- Cycling the three blocks preserves and reflects the link relation. -/
theorem link_cycle (k : ℕ) (x y z : Block) : link k x y z ↔ link k y z x := by
  have e : ∀ a b c : Digit, Accept a b c ↔ Accept b c a := by decide +kernel
  match k with
  | 0 => exact e _ _ _
  | 1 => exact and_congr (e _ _ _) (e _ _ _)
  | _ + 2 => exact and_congr (and_congr (e _ _ _) (e _ _ _)) (and_congr (e _ _ _) (e _ _ _))

/-- At level `k ≤ 2`, three linked blocks have total weight `2^(k+1)`. -/
theorem link_weight {k : ℕ} (hk : k ≤ 2) {x y z : Block} (h : link k x y z) :
    weight k x + weight k y + weight k z = 2 ^ (k + 1) := by
  have e (a b c : Digit × Digit) (h : Linked a b c) :
      pairWeight a + pairWeight b + pairWeight c = 4 := by
    unfold pairWeight
    have := letter_sum _ _ _ h.1
    have := letter_sum _ _ _ h.2
    omega
  match k with
  | 0 => exact letter_sum _ _ _ h
  | 1 => exact e _ _ _ h
  | 2 =>
    change Linked x.1 y.1 z.1 ∧ Linked x.2 y.2 z.2 at h
    have := e _ _ _ h.1
    have := e _ _ _ h.2
    simp only [weight]; omega
  | _ + 3 => omega

/-- Clearing unused places preserves weight at the same level. -/
theorem weight_clear (k : ℕ) (x : Block) : weight k (clear k x) = weight k x := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Clearing unused places preserves the tag at the same level. -/
theorem tag_clear (k : ℕ) (x : Block) : tag k (clear k x) = tag k x := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Clearing twice at a fixed level is the same as clearing once. -/
theorem clear_clear (k : ℕ) (x : Block) : clear k (clear k x) = clear k x := by
  match k with | 0 | 1 | _ + 2 => rfl

/-- Taking the dual twice gives the cleared block. -/
theorem dual_dual (k : ℕ) (x : Block) : dual k (dual k x) = clear k x := by
  have e (i : Digit) := (digit_rules i).2.2.1
  match k with | 0 | 1 | _ + 2 => simp [dual, bar, clear, e]

/-- In a linked triple with zero first weight, the cleared second block is the dual of the third. -/
theorem link_forced {k : ℕ} {x y z : Block} (h : link k x y z) (hx : weight k x = 0) :
    clear k y = dual k z := by
  have e (a b c : Digit × Digit) (ha : pairWeight a = 0) (hl : Linked a b c) :
      b = (cwReverse c.1, cwReverse c.2) := by
    simp only [pairWeight, Nat.add_eq_zero_iff] at ha
    exact Prod.ext (letter_forced _ _ _ hl.1 ha.1) (letter_forced _ _ _ hl.2 ha.2)
  match k with
  | 0 =>
    exact congrArg (fun i : Digit => ((i, (0 : Digit)), (0 : Digit), (0 : Digit)))
      (letter_forced _ _ _ h hx)
  | 1 => exact Prod.ext (e _ _ _ hx h) rfl
  | _ + 2 =>
    change Linked x.1 y.1 z.1 ∧ Linked x.2 y.2 z.2 at h
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp (show pairWeight x.1 + pairWeight x.2 = 0 from hx)
    exact Prod.ext (e _ _ _ h₁ h.1) (e _ _ _ h₂ h.2)

/-- At level `k ≤ 2`, a block and its dual have total weight `2^(k+1)`. -/
theorem dual_weight {k : ℕ} (hk : k ≤ 2) (x : Block) :
    weight k x + weight k (dual k x) = 2 ^ (k + 1) := by
  have e (i : Digit) := (digit_rules i).2.2.2
  rw [dual, weight_clear]
  have := e x.1.1
  have := e x.1.2
  have := e x.2.1
  have := e x.2.2
  match k with
  | 0 | 1 | 2 => simp only [weight, bar, pairWeight]; omega
  | _ + 3 => omega

/-- At level at most two, taking the dual preserves the tag. -/
theorem dual_tag {k : ℕ} (hk : k ≤ 2) (x : Block) : tag k (dual k x) = tag k x := by
  have e : ∀ i : Fin 3, ∀ y : Block, tag i (dual i y) = tag i y := by decide +kernel
  exact e ⟨k, by omega⟩ x

private theorem weight_bound {k : ℕ} (hk : k ≤ 2) (x : Block) : weight k x ≤ 2 ^ (k + 1) := by
  have := dual_weight hk x
  omega

/-- At level at most two, the tag is a valid class index for the block's weight. -/
theorem tag_bound {k : ℕ} (hk : k ≤ 2) (x : Block) : tag k x < classes k (weight k x) := by
  have e : ∀ i : Fin 3, ∀ y : Block, tag i y < classes i (weight i y) := by decide +kernel
  exact e ⟨k, by omega⟩ x

/-- For `k < 2`, a level-`k+1` link is equivalent to level-`k` links on both halves. -/
theorem cut_link {k : ℕ} (hk : k < 2) (x y z : Block) : link (k + 1) x y z ↔
    link k (lhs k x) (lhs k y) (lhs k z) ∧ link k (rhs k x) (rhs k y) (rhs k z) := by
  match k with | 0 | 1 => rfl | _ + 2 => omega

/-- For `k < 2`, the left child of a combination is its cleared first input. -/
theorem left_combine {k : ℕ} (hk : k < 2) (x y : Block) :
    lhs k (combine k x y) = clear k x := by
  match k with | 0 | 1 => rfl | _ + 2 => omega

/-- For `k < 2`, the right child of a combination is its cleared second input. -/
theorem right_combine {k : ℕ} (hk : k < 2) (x y : Block) :
    rhs k (combine k x y) = clear k y := by
  match k with | 0 | 1 => rfl | _ + 2 => omega

set_option maxHeartbeats 8000000 in
-- Count the canonical blocks for each of the 30 nonempty classes.
/-- For `k ≤ 2`, `j ≤ 2^(k+1)` and `i < classes k j`, the class size is entry `i` of
`masses k j`. -/
theorem class_card {k j i : ℕ} (hk : k ≤ 2) (hj : j ≤ 2 ^ (k + 1)) (hi : i < classes k j) :
    Fintype.card (Class k j i) = (masses k j)[i]?.getD 0 := by
  have check : ∀ a : Fin 3, ∀ b : Fin (2 ^ (a.val+1) + 1), ∀ c : Fin (classes a b),
      Fintype.card (Class a b c) = (masses a b)[c.val]?.getD 0 := by decide +kernel
  exact check ⟨k, by omega⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨i, hi⟩

/-- The only restriction on the price is `2 * f 3 = f 2 + f 4` at level two and weight four. -/
def LinearTag (k j : ℕ) (f : ℕ → ℤ) := k = 2 → j = 4 → 2 * f 3 = f 2 + f 4

/-- Multiply the price at the contributed tag by its contribution multiplicity. -/
def halfPrice (k a b : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  let m := contribution k a b i
  (m.2 : ℤ) * f m.1

private def identityCases (a b t : ℕ) (l r : ℕ × ℕ) : Prop :=
  (l = (t, 2) ∧ r.2 = 0) ∨ (l.2 = 0 ∧ r = (t, 2)) ∨
  (l = (t, 1) ∧ r = (t, 1)) ∨
  (a = 2 ∧ b = 2 ∧ t = 3 ∧ (l = (2, 1) ∧ r = (4, 1) ∨ l = (4, 1) ∧ r = (2, 1)))

private theorem tag_cases {k : ℕ} (hk : k < 2) (x y : Block) :
    let a := weight k x
    let b := weight k y
    let t := tag (k + 1) (combine k x y)
    identityCases a b t (contribution k a b (tag k x)) (contribution k b a (tag k y)) := by
  match k with
  | 0 =>
    have e : ∀ a b : Digit, identityCases (cwWeight a) (cwWeight b) (subtag (a, b))
        (contribution 0 (cwWeight a) (cwWeight b) 0)
        (contribution 0 (cwWeight b) (cwWeight a) 0) := by
      unfold identityCases
      decide +kernel
    exact e x.1.1 y.1.1
  | 1 =>
    have e : ∀ a b : Fin 5, ∀ i : Fin (classes 1 a), ∀ j : Fin (classes 1 b),
        identityCases a b (tag4 a b i j) (contribution 1 a b i) (contribution 1 b a j) := by
      unfold identityCases
      decide +kernel
    exact e ⟨weight 1 x, Nat.lt_succ_of_le (weight_bound (by decide) x)⟩
      ⟨weight 1 y, Nat.lt_succ_of_le (weight_bound (by decide) y)⟩
      ⟨tag 1 x, tag_bound (by decide) x⟩ ⟨tag 1 y, tag_bound (by decide) y⟩
  | _ + 2 => omega

/-- For `k < 2` and a `LinearTag` price at the parent level and combined weight, twice the parent
price equals the sum of the two half prices. -/
theorem price_combine {k : ℕ} (hk : k < 2) (x y : Block) {f : ℕ → ℤ}
    (hf : LinearTag (k + 1) (weight k x + weight k y) f) :
    2 * f (tag (k + 1) (combine k x y)) =
      halfPrice k (weight k x) (weight k y) f (tag k x) +
      halfPrice k (weight k y) (weight k x) f (tag k y) := by
  have e := tag_cases hk x y
  unfold halfPrice
  dsimp only at e ⊢
  rcases e with ⟨e, d⟩ | ⟨e, d⟩ | ⟨e, d⟩ | ⟨a, b, t, c⟩
  · simp [e, d]
  · simp [e, d]
  · simp [e, d, two_mul]
  · have hk' : k + 1 = 2 := by
      by_contra h
      have : k = 0 := by omega
      subst k
      have ee : ∀ a b : Digit, subtag (a, b) ≠ 3 := by decide +kernel
      exact ee x.1.1 y.1.1 t
    rw [t, hf hk' (by omega)]
    rcases c with ⟨h, j⟩ | ⟨h, j⟩ <;> simp [h, j, add_comm]

/-- For `k < 2`, combining two triples gives a link at level `k+1` exactly when both triples link
at level `k`. -/
theorem combine_link {k : ℕ} (hk : k < 2) (x y z x' y' z' : Block) :
    link (k + 1) (combine k x x') (combine k y y') (combine k z z') ↔
      link k x y z ∧ link k x' y' z' := by
  match k with | 0 | 1 => rfl | _ + 2 => omega

/-- For `k < 2`, the combined weight at level `k+1` is the sum of the two weights at level `k`. -/
theorem combine_weight {k : ℕ} (hk : k < 2) (x y : Block) :
    weight (k + 1) (combine k x y) = weight k x + weight k y := by
  match k with | 0 | 1 => rfl | _ + 2 => omega

end Cslib.Complexity.Algebraic.CyclicProducts.Internal
