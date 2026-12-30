/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Grid
import Mathlib.Tactic

/-!
# Signed product boundary and its transpose in cell coordinates
-/

@[expose] public section
namespace CellularHomology.ProjectiveProduct
variable {m n : ℕ} {A : Type} [AddCommGroup A]

-- The sign in the vertical part of the product boundary is the parity of the left dimension.
def orient (i : ℕ) (x : A) := if i % 2 = 0 then x else -x

-- The other two positions in a square are indexed in the order (high,low), (low,high).
def differential (co : Bool) (x : Position m n → A) : Position m n → A
  | .single .. => 0
  | .lower (.vertical i q) => if co then 0 else orient i.val.val (2 • x (.upper (.vertical i q)))
  | .upper (.vertical i q) => if co then orient i.val.val (2 • x (.lower (.vertical i q))) else 0
  | .lower (.horizontal p j) => if co then 0 else 2 • x (.upper (.horizontal p j))
  | .upper (.horizontal p j) => if co then 2 • x (.lower (.horizontal p j)) else 0
  | .lower (.first p q) =>
      if co then 0 else 2 • (x (.upper (.first p q)) - x (.lower (.second p q)))
  | .upper (.first p q) => if co then 2 • x (.lower (.first p q)) else 2 • x (.upper (.second p q))
  | .lower (.second p q) =>
      if co then -(2 • x (.lower (.first p q))) else 2 • x (.upper (.second p q))
  | .upper (.second p q) =>
      if co then 2 • (x (.upper (.first p q)) + x (.lower (.second p q))) else 0

-- Read the two independent arrows after the integral middle-degree basis change.
def normal (co : Bool) (x : Position m n → A) : Position m n → A
  | .single .. => 0
  | .lower a => if co then 0 else 2 • x (.upper a)
  | .upper a => if co then 2 • x (.lower a) else 0

def shear (co inv : Bool) (x : Position m n → A) : Position m n → A
  | .upper (.vertical i q) => orient i.val.val (x (.upper (.vertical i q)))
  | .upper (.first p q) => if co then x (.upper (.first p q)) else
      if inv then x (.upper (.first p q)) + x (.lower (.second p q))
      else x (.upper (.first p q)) - x (.lower (.second p q))
  | .lower (.second p q) => if co then
      if inv then x (.lower (.second p q)) - x (.upper (.first p q))
      else x (.lower (.second p q)) + x (.upper (.first p q))
    else x (.lower (.second p q))
  | z => x z

lemma undo (co inv : Bool) (x : Position m n → A) : shear co (!inv) (shear co inv x) = x := by
  funext z; cases co <;> cases inv <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals first | solve | simp [shear] | simp only [shear, orient]; split_ifs <;> simp

/-- **The signed projective grid has two independent doubling arrows on each square.**
In each square of adjacent cell pairs, write $a,b$ for the mixed coordinates in the order
(upper, lower), (lower, upper). The chain change $(a,b)\mapsto(a-b,b)$ and the cochain change
$(a,b)\mapsto(a,b+a)$ turn the differential into separate doubling maps. On a vertical strip
the upper coordinate is multiplied by the sign of the left cell; the horizontal strip is unchanged.

Source: Derived here for the cellular computation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280. Example 3B.4, printed p. 272, gives the mixed torsion class
and its cellular cycle representative. -/
lemma diagonal (co : Bool) (x : Position m n → A) :
    shear co false (differential co x) = normal co (shear co false x) := by
  funext z; cases co <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals simp only [differential, normal, shear, orient, two_nsmul, Bool.false_eq_true,
    ite_false, ite_true]
  all_goals (try split_ifs) <;> abel

lemma square_zero (co : Bool) (x : Position m n → A) : differential co (differential co x) = 0 := by
  funext z; cases co <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals simp [differential, orient]

end CellularHomology.ProjectiveProduct
