/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.NashAdjustment

open Convexity Finset MixedNashExistence

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
variable (u : I → (∀ i, A i) → ℝ) (p : ∀ i, StdSimplex ℝ (A i))

/-- **Positive deviation gain.** At a mixed profile $p$, keep the positive part of the change
in the player's expected payoff from replacing its strategy by a specified pure action.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.1, proof of Theorem 5.1.1, pp. 99–100.
The book writes this gain for a two-player payoff matrix. The definition for any finite family
of players and action sets is given here. -/
noncomputable def excess (i : I) (a : A i) : ℝ :=
  max 0 (pureExpectedPayoff u p i a - expectedPayoff u p i)

private theorem denom_pos (i : I) : 0 < 1 + ∑ a, excess u p i a :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_left ..)

/-- **Nash's payoff adjustment.** For each player, add the positive deviation gain to each
action's probability and normalize the resulting weights to sum to one. All deviation gains
are computed at the original profile.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.1, proof of Theorem 5.1.1, pp. 99–100.
The source constructs the adjustment in its two-player proof. The simultaneous update for a
finite family of players is defined here. -/
noncomputable def adjusted (i : I) : StdSimplex ℝ (A i) := by
  have hd : 0 < 1 + ∑ a, excess u p i a :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => le_max_left ..)
  exact StdSimplex.ofWeights
    (fun a => ((p i).weights a + excess u p i a) / (1 + ∑ b, excess u p i b))
    (fun a => div_nonneg (add_nonneg ((p i).weights_nonneg a) (le_max_left ..)) hd.le)
    (by rw [← sum_div, sum_add_distrib, (p i).total_of_fintype, div_self hd.ne'])

/-- **Exact gain from a unilateral Nash adjustment.** In a game with finitely many players,
each with finitely many actions, hold all the other players fixed.
The updated player's payoff rises by the sum of squared positive deviation gains divided by
one plus the sum of those gains. The increment is strictly positive precisely when some pure
action was better than its original mixture.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.1, proof of Theorem 5.1.1 and (5.1), pp. 99–100,
for strict unilateral improvement; the normalized sum-of-squares identity is proved here.
The source calculation is for two players; the identity for each player in a general finite
game is proved here. -/
theorem adjustment_payoff_gain (i : I) :
    expectedPayoff u (Function.update p i (adjusted u p i)) i - expectedPayoff u p i =
      (∑ a, (excess u p i a)^2) / (1 + ∑ a, excess u p i a) := by
  let V := expectedPayoff u p i
  let U := pureExpectedPayoff u p i
  let c := excess u p i
  have hg (a : A i) : c a * U a = (c a)^2 + c a * V := by
    change max 0 (U a - V) * U a = max 0 (U a - V)^2 + max 0 (U a - V) * V
    rcases le_or_gt (U a) V with h | h
    · rw [max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonneg.mpr h.le)]; ring
  have hv : ∑ a, (p i).weights a * U a = V := (expectedPayoff_eq_sum u p i).symm
  rw [expectedPayoff_update_eq_sum]
  simp only [adjusted, StdSimplex.ofWeights_weights]
  change (∑ a, ((p i).weights a + c a) / (1 + ∑ b, c b) * U a) - V = _
  simp_rw [div_mul_eq_mul_div, add_mul, hg]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, hv]
  change (V + ((∑ a, (c a)^2) + (∑ a, c a) * V)) / (1 + ∑ a, c a) - V =
    (∑ a, (c a)^2) / (1 + ∑ a, c a)
  have h : (1 + ∑ a, c a) ≠ 0 := (denom_pos u p i).ne'
  field_simp; ring

/-- **Fixed profiles of the Nash adjustment.** In a game with finitely many players, each with
finitely many actions, the rule preserves the whole profile precisely at a mixed Nash
equilibrium. This is a fixed-point criterion; it does not assert convergence
of repeated application of the rule.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.1, proof of Theorem 5.1.1, pp. 99–100.
The book identifies fixed points in its two-player construction. The equivalence for any
finite family of players with finite nonempty action sets is proved here. -/
theorem adjusted_eq_iff_nash : adjusted u p = p ↔ IsMixedNash u p := by
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  constructor
  · intro h i a
    have e := adjustment_payoff_gain u p i
    rw [h, Function.update_eq_self, sub_self] at e
    have zero := (div_eq_zero_iff.mp e.symm).resolve_right (denom_pos u p i).ne'
    have each := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => sq_nonneg (excess u p i j)).mp
      zero a (mem_univ a)
    exact sub_nonpos.mp ((le_max_right 0 _).trans (show excess u p i a ≤ 0 by nlinarith))
  · intro h; funext i
    have hz (a : A i) : excess u p i a = 0 := max_eq_left (sub_nonpos.mpr (h i a))
    apply StdSimplex.ext; ext a; simp [adjusted, hz]

end MathlibExt.GameTheory.NashAdjustment
