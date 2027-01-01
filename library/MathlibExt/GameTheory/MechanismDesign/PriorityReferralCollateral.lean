/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Face budgets and cash reserves under a priority referral rule -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityReferralCollateral

/-- **Two posted bonuses for a priority order.** Two independent referrals have
interior target success probabilities $p,q$. The first referrer is paid whenever it
succeeds; the second is paid only for a success after the first fails. Take as inputs
the strictly positive marginal incentives $A,B$ that would be required without a
competing claim. For this priority order the posted face amounts are $A$ and
$B/(1-p)$. They are listed in priority order. At most one is ever paid, so funding
the largest possible cash payment differs from budgeting the sum of the two quotes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The priority rule and its target reward inputs are specified here. -/
def offers (A B p : ℝ) := (A, B / (1 - p))

/-- **Choosing priority by the sum of bonus quotes can almost double required cash.**
For arbitrary positive marginal rewards and two success probabilities strictly between
zero and one, compare the two possible priority orders. If the first order minimizes
the posted sum, its largest payment is strictly less than twice that of the other
order. Conversely every real factor $1<R<2$ occurs with positive rewards and interior
probabilities: one order has strictly smaller total face amount but its peak cash bill
is exactly $R$ times that of the other. Both orders deliver the stipulated expected marginal
rewards at the given success probabilities. This is neither an expected-payout comparison nor
a comparison across different targets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The disagreement of the two funding comparisons is established here. -/
theorem conflict :
    let sum := fun x : ℝ × ℝ => x.1 + x.2
    let peak := fun x : ℝ × ℝ => max x.1 x.2
    (∀ A B : ℝ, 0<A → 0<B → ∀ p ∈ Set.Ioo (0 : ℝ) 1,∀ q ∈ Set.Ioo (0 : ℝ) 1,
      sum (offers A B p)≤sum (offers B A q) → peak (offers A B p)<2 * peak (offers B A q)) ∧
      ∀ R ∈ Set.Ioo (1 : ℝ) 2,∃ A B : ℝ, 0<A ∧ 0<B ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        ∃ q ∈ Set.Ioo (0 : ℝ) 1, sum (offers A B p)<sum (offers B A q) ∧
          peak (offers A B p)=R * peak (offers B A q) := by
  intro S P; constructor
  · intro A B ap bp p hp q hq order
    have pos := div_pos bp (sub_pos.mpr hp.2)
    have l := le_max_left B (A / (1 - q)); have r := le_max_right B (A / (1 - q))
    dsimp [S, offers] at order; dsimp [P, offers]
    apply max_lt <;> linarith only [order, pos, ap, l, r]
  · intro R h; let q := R / 2; let A := 1 - q; let p := 1 - 1 / R
    have rp : 0<R := lt_trans zero_lt_one h.1
    have hi : q<1 := by dsimp [q]; linarith only [h.2]
    have qp : 0<q := by dsimp [q]; linarith only [h.1]
    have pp : p ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [p]; exact ⟨sub_pos.mpr ((div_lt_one rp).2 h.1), by linarith only [one_div_pos.mpr rp]⟩
    have eq : 1 / (1 - p)=R := by dsimp [p]; rw [sub_sub_cancel]; field_simp
    refine ⟨A, 1, sub_pos.mpr hi, zero_lt_one, p, pp, q,⟨qp, hi⟩, ?_, ?_⟩
    · dsimp [S, offers]; rw [eq]; dsimp [A]; rw [div_self (sub_ne_zero.mpr hi.ne')]
      dsimp [q]; linarith only [h.2]
    · dsimp [P, offers]; rw [eq]; dsimp [A]; rw [div_self (sub_ne_zero.mpr hi.ne'), max_self,
        max_eq_right (by linarith only [h.1, qp])]; ring

end MathlibExt.GameTheory.PriorityReferralCollateral
