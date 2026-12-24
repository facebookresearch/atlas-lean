/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Disagreement regions for finite menus of agreements -/

@[expose] public section
namespace MathlibExt.GameTheory.DisagreementCells

/-- **Product-optimal offer at a disagreement point.** For a menu of payoff pairs and an
outside option $(u,v)$, an offer in the menu wins if its gain product is at least that of
every competitor. Apply this test to a menu consisting of individually rational offers; on a
common rectangle below all offers the menu need not be changed when the disagreement moves.
No convexification by randomizing over offers is assumed. Ties are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, maximizes the product
of nonnegative surpluses. The finite-menu comparison predicate is defined here. -/
def Wins {I : Type*} (x y : I → ℝ) (u v : ℝ) (i : I) :=
  ∀ j, (x j - u) * (y j - v) ≤ (x i - u) * (y i - v)

/-- **Affine inequalities for the disagreement cell.** Holding the menu fixed, each offer
beats a competitor when a single affine inequality in the disagreement pair holds. Their
intersection describes every disagreement point at which that offer is optimal, with ties
retained. In particular if the same offer wins at both ends of a segment of individually
rational disagreement points it wins throughout the segment. The statement works even for
infinite menus when a maximizing offer is specified.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the product
objective. The affine cell and its segment property are proved here. -/
theorem cell {I : Type*} (x y : I → ℝ) (u v : ℝ) (i : I) :
    (Wins x y u v i ↔ ∀ j, u * (y i - y j) + v * (x i - x j) ≤ x i * y i - x j * y j) ∧
      ∀ u' v' t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → Wins x y u v i → Wins x y u' v' i →
        Wins x y ((1 - t) * u + t * u') ((1 - t) * v + t * v') i := by
  have lin (a b : ℝ) : Wins x y a b i ↔ ∀ j,
      a * (y i - y j) + b * (x i - x j) ≤ x i * y i - x j * y j := by
    constructor <;> intro h j <;> linarith [h j]
  refine ⟨lin u v, ?_⟩; intro u' v' t ht h h'; apply (lin ..).2; intro j
  linarith [mul_le_mul_of_nonneg_left ((lin u v).1 h j) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left ((lin u' v').1 h' j) ht.1]

/-- **Direction and location of a switch.** Keep the second outside payoff $v$ fixed and
raise the first from $u$ to $u'$. Any maximizing offer at $u'$ has no larger second payoff
than any maximizing offer at $u$. If the two second payoffs differ, there is a unique
pairwise crossing, computable from the two offers and $v$; it lies between $u$ and $u'$.
The formula is a comparison of the two offers, not a claim that a third offer cannot win
when the two tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, uses the disagreement
payoffs in the surplus product. This switching order and pairwise crossing are proved here. -/
theorem switch_point {I : Type*} (x y : I → ℝ) (u u' v : ℝ) (rise : u < u') (i j : I)
    (first : Wins x y u v i) (last : Wins x y u' v j) : y j ≤ y i ∧
    (y j < y i → let c := (x i * y i - x j * y j - v * (x i - x j)) / (y i - y j)
    c ∈ Set.Icc u u' ∧ ∀ a : ℝ, ((x i - a) * (y i - v) = (x j - a) * (y j - v) ↔ a=c)) := by
  have lo := first j; have hi := last i
  constructor
  · by_contra! h; nlinarith [mul_pos (sub_pos.mpr rise) (sub_pos.mpr h)]
  · intro h c; have pos := sub_pos.mpr h
    refine ⟨⟨(le_div_iff₀ pos).2 (by linarith), (div_le_iff₀ pos).2 (by linarith)⟩, ?_⟩
    intro a; dsimp only [c]; rw [eq_div_iff pos.ne']; constructor <;> intro eq <;> linarith

end MathlibExt.GameTheory.DisagreementCells
