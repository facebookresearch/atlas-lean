/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

public section

namespace MathlibExt.GameTheory.SocialChoice

open ArrowWanted Finset

private lemma rankAbove_of_position {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    (r : A ≃ Fin m) (p : StrictTotalOrder A) (h : ∀ a b, p.lt a b ↔ r a < r b) (a : A) :
    rankAbove p a = (r a).val := by
  classical
  rw [rankAbove, ← Fin.card_Iio (r a)]
  apply Finset.card_equiv r
  intro b
  simpa only [mem_filter, mem_univ, true_and, mem_Iio] using h b a

/-- **Cancellation of a ranking cycle for positional scoring.** In an election with finitely many
voters, $m>0$ candidates and a fixed nonincreasing real vector of position weights, add $m$
ballots consisting of all cyclic shifts of one ordering. The score comparison of every two
candidates is unchanged,
including equality. Thus the cycle can equally be removed. Nonincreasing weights are the
source's convention for a positional voting rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §13.5(5), pp. 220–221, defines cycle cancellation, and §13.6,
p. 222, states it for positional rules with nonincreasing weights. The equal-score increment
and resulting exact preservation of weak comparisons and ties for a full cycle are proved here. -/
theorem positionalScoring_cancel_cycle {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    {m : ℕ} [NeZero m] (r : A ≃ Fin m) (w : ℕ → ℝ) (_hw : AntitoneOn w (Set.Iio m))
    (P : Profile A I) (Q : Profile A (I ⊕ Fin m)) (hP : ∀ i, Q (.inl i) = P i)
    (hrot : ∀ (j : Fin m) (a b : A), (Q (.inr j)).lt a b ↔ r a + j < r b + j) (a b : A) :
    let full := fun x ↦ ∑ i, w (rankAbove (Q i) x)
    let base := fun x ↦ ∑ i, w (rankAbove (P i) x)
    (full a ≤ full b ↔ base a ≤ base b) ∧ (full a = full b ↔ base a = base b) := by
  classical
  intro full base
  have hr (j : Fin m) (x : A) : rankAbove (Q (.inr j)) x = (r x + j).val :=
    rankAbove_of_position (r.trans (Equiv.addRight j)) _ (hrot j) x
  have hincr (x : A) : full x = base x + ∑ j : Fin m, w j.val := by
    simp only [full, base, Fintype.sum_sum_type, hP, hr]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (r x)) _ _ (fun j ↦ rfl)
  rw [hincr, hincr]; simp

end MathlibExt.GameTheory.SocialChoice
