/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Chains
import Mathlib.Tactic

/-!
# Tracing the attaching word in the two-sheeted cellular graph
-/

public section
namespace CellularHomology.CrosscapSigns
variable {g : ℕ} (e : Fin g → Bool)

private lemma squares_prod (l : List (Fin g)) :
    ((squares l).map FreeGroup.of).prod = (l.map fun i => FreeGroup.of i ^ 2).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change FreeGroup.of i * (FreeGroup.of i * ((squares l).map FreeGroup.of).prod) = _
    rw [ih, ← mul_assoc, ← pow_two]; rfl

lemma relator_squares (g : ℕ) : ((polygon g).map FreeGroup.of).prod =
    ((List.finRange g).map fun i => FreeGroup.of i ^ 2).prod := squares_prod _

private def negative (u : ℤˣ) : Bool := decide (u = -1)

noncomputable def characters (g : ℕ) :
    (Fin g → Bool) ≃ (SurfacePresentation.nonorientableSurfaceGroup g →* ℤˣ) where
  toFun := character
  invFun f i := negative (f (PresentedGroup.of i))
  left_inv c := by
    funext i; change negative (character c (PresentedGroup.of i)) = c i
    rw [character_generator]; cases h : c i <;> simp [negative, unitSign, h]
  right_inv f := by
    apply PresentedGroup.ext; intro i; rw [character_generator]
    rcases Int.units_eq_one_or (f (PresentedGroup.of i)) with h | h <;> simp [unitSign, negative, h]

abbrev weight (s : Bool) : ℤ := if s then -1 else 1

@[expose] def finish : List (Fin g) → Bool → Bool
  | [], s => s
  | i :: l, s => finish l (s ^^ e i)

@[expose] def traversals : List (Fin g) → Bool → Fin g → Bool → ℤ
  | [], _, _, _ => 0
  | i :: l, s, a, t => (if i = a ∧ s = t then 1 else 0) + traversals l (s ^^ e i) a t

lemma squares_close (l : List (Fin g)) (s : Bool) : finish e (squares l) s = s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change finish e (squares l) ((s ^^ e i) ^^ e i) = s
    cases h : e i <;> simpa using ih

/-- **The signed polygon coordinate is the difference of the two lifted edge counts.**
Lift a word of forward edge traversals (generators without inverses) from either sheet. A
reversing edge swaps the sheets, and a preserving edge fixes them. The positive-sheet count
minus the negative-sheet count on edge $i$ is the signed coordinate times the starting sign.
The attaching word, a product of squares, lifts to a closed walk.

Source: Derived here for the polygon model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation-system groups. Example 3H.3, printed
pp. 329–330, gives the double-cover interpretation as background. -/
theorem signed_count (l : List (Fin g)) (s : Bool) (a : Fin g) :
    traversals e l s a false - traversals e l s a true = weight s * walk e l a := by
  induction l generalizing s with
  | nil => simp [traversals, walk]
  | cons i l ih =>
    simp only [traversals, walk]; rw [add_sub_add_comm, ih]
    have hs : weight (s ^^ e i) = weight s * sgn e i := by
      cases h : e i <;> cases s <;> simp [weight, sgn, unitSign, h]
    rw [hs, mul_add, mul_assoc]; congr 1
    by_cases h : i = a <;> cases s <;> simp [h, weight]

lemma walk_boundary (l : List (Fin g)) :
    lower e (walk e l) = (((l.map (unitSign e)).prod : ℤˣ) : ℤ) - 1 := by
  induction l with
  | nil => change lower e 0 = (1 : ℤ) - 1; simp
  | cons i l ih =>
    have h : walk e (i :: l) = edge i + sgn e i • walk e l := by
      funext t; by_cases ht : i = t <;> simp [walk, edge, ht, eq_comm]
    rw [h, map_add, map_zsmul, lower_edge, ih]
    change (sgn e i - 1) + sgn e i • ((((l.map (unitSign e)).prod : ℤˣ) : ℤ) - 1) =
      sgn e i * (((l.map (unitSign e)).prod : ℤˣ) : ℤ) - 1
    rw [zsmul_eq_mul, Int.cast_id]; ring

end CellularHomology.CrosscapSigns
