/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinates for a normalized two-by-two table -/

@[expose] public section

namespace BinaryTable

/-- Over a commutative ring, reconstruct the four entries of a table of total one from
its `true` row and column sums `p, q` and its determinant `d`. In the order `tt, tf, ft, ff`
the entries are `pq+d`, `p(1-q)-d`, `(1-p)q-d`, `(1-p)(1-q)+d`. No sign bounds are imposed.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.3), generalized here. -/
def ofMargins {R : Type*} [CommRing R] (p q d : R) : Bool × Bool → R
  | (true, true) => p * q + d
  | (true, false) => p * (1 - q) - d
  | (false, true) => (1 - p) * q - d
  | (false, false) => (1 - p) * (1 - q) + d

/-- For arbitrary `p, q, d` in a commutative ring, the table reconstructed by `ofMargins`
has total one, first row sum `p`, first column sum `q`, and determinant `d` (first means `true`).
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.3). -/
theorem ofMargins_coordinates {R : Type*} [CommRing R] (p q d : R) :
    let x := ofMargins p q d
    x (true, true) + x (true, false) + x (false, true) + x (false, false) = 1 ∧
      x (true, true) + x (true, false) = p ∧ x (true, true) + x (false, true) = q ∧
      x (true, true) * x (false, false) - x (true, false) * x (false, true) = d := by
  dsimp [ofMargins]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Any two-by-two table over a commutative ring whose four entries sum to one is recovered
from the sum of its `true` row, the sum of its `true` column, and its determinant.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.3). -/
theorem ofMargins_eq {R : Type*} [CommRing R] (x : Bool × Bool → R)
    (h : x (true, true) + x (true, false) + x (false, true) + x (false, false) = 1) :
    ofMargins (x (true, true) + x (true, false)) (x (true, true) + x (false, true))
      (x (true, true) * x (false, false) - x (true, false) * x (false, true)) = x := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp only [ofMargins]
  · linear_combination (x (true, true) - 1) * h
  · linear_combination -x (true, true) * h
  · linear_combination -x (true, true) * h
  · linear_combination x (true, true) * h

/-- Over a linearly ordered commutative ring the four cells are nonnegative exactly when
`-min(pq,(1-p)(1-q)) ≤ d ≤ min(p(1-q),(1-p)q)`. These inequalities already imply that both
margins lie between zero and one, so no independent assumption on the margins is required.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.4). -/
theorem ofMargins_nonneg_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (p q d : R) : (∀ g, 0 ≤ ofMargins p q d g) ↔
      -(min (p * q) ((1 - p) * (1 - q))) ≤ d ∧ d ≤ min (p * (1 - q)) ((1 - p) * q) := by
  rw [neg_le, le_min_iff, le_min_iff]
  constructor
  · intro h
    exact ⟨⟨by linarith [show 0 ≤ p * q + d from h (true, true)],
      by linarith [show 0 ≤ (1 - p) * (1 - q) + d from h (false, false)]⟩,
      sub_nonneg.mp (h (true, false)), sub_nonneg.mp (h (false, true))⟩
  · rintro ⟨⟨h₁, h₄⟩, h₂, h₃⟩ ⟨a, b⟩
    cases a <;> cases b <;> simp only [ofMargins] <;> linarith

end BinaryTable
