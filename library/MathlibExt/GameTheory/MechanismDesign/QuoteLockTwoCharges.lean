/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pricing a right to recall a supplier quote -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuoteLockTwoCharges

/-- **Expected receipts from keeping a supplier's quote open.** An initial and a
subsequent price are independent and uniform on the unit interval. After seeing the
first price the buyer can pay $g^2/2$ to keep it available. Exercising later costs
an additional $e$ above the initial price. Only the fees accrue to the clearinghouse.
For $g,e\ge0$ the buyer minimizes expected cost, declining enrollment on ties and exercising
only when strictly cheaper. At initial price $p$ the option saves $\max(0,1-p-e)^2/2$
net of the exercise fee $e$ but before the enrollment fee. The buyer enrolls only when
this strictly exceeds $g^2/2$, giving mass
$a=\max(0,1-e-g)$. Enrollees exercise with probability $1-p-e$. The formula aggregates
both charges; $g$ parametrizes all nonnegative enrollment fees.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs
from individual choices. The quote lock and the two charges are specified here. -/
def receipts (g e : ℝ) :=
  let a := max 0 (1 - e - g)
  a * g ^ 2 / 2 + e * a * (1 - e - a / 2)

/-- **Two charges earn strictly more than either charge for a quote lock.** For
all nonnegative enrollment and exercise charges in the uniform quote model, receipts
are at most $2/25$. Equality requires an enrollment fee of $2/25$ and an exercise
fee of $1/5$, at which two fifths of buyers enroll. With either charge forbidden
the maximum falls to $2/27$: the sole enrollment fee must be $2/9$, or the sole
exercise fee must be $1/3$. There is no restriction that excludes prices which
attract nobody. Tie decisions on a single price do not change aggregate receipts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
alternatives. The optimal fees and both restricted comparisons are derived here. -/
theorem prices (g e : ℝ) (ng : 0 ≤ g) (ne : 0 ≤ e) :
    receipts g e ≤ 2 / 25 ∧ (receipts g e=2 / 25 ↔ g=2 / 5 ∧ e=1 / 5) ∧
      (e=0 → receipts g e ≤ 2 / 27 ∧ (receipts g e=2 / 27 ↔ g=2 / 3)) ∧
      (g=0 → receipts g e ≤ 2 / 27 ∧ (receipts g e=2 / 27 ↔ e=1 / 3)) := by
  by_cases empty : 1 - e - g≤0
  · have zero : receipts g e=0 := by rw [receipts, max_eq_left empty]; ring
    rw [zero]; refine ⟨by norm_num, ?_, ?_, ?_⟩
    · constructor
      · intro bad; norm_num at bad
      · rintro ⟨rfl, rfl⟩; norm_num at empty
    · rintro rfl; refine ⟨by norm_num, ?_⟩; constructor
      · intro bad; norm_num at bad
      · rintro rfl; norm_num at empty
    · rintro rfl; refine ⟨by norm_num, ?_⟩; constructor
      · intro bad; norm_num at bad
      · rintro rfl; norm_num at empty
  let a := 1 - e - g; have ap : 0<a := lt_of_not_ge empty
  have mass : a + e + g=1 := by dsimp [a]; ring
  have rev : receipts g e=a * g ^ 2 / 2 + e * a * (1 - e - a / 2) := by
    rw [receipts, max_eq_right ap.le]
  have correct : g=2 / 5 ∧ e=1 / 5 → receipts g e=2 / 25 := by
    rintro ⟨rfl, rfl⟩; norm_num [receipts]
  have mono (x : ℝ) (limit : x≤1) : x * (1 - x) ^ 2 / 2≤2 / 27 ∧
      (x * (1 - x) ^ 2 / 2=2 / 27 ↔ x=1 / 3) := by
    have eq : 2 / 27 - x * (1 - x) ^ 2 / 2=(x - 1 / 3) ^ 2 * (4 / 3 - x) / 2 := by ring
    have pos : 0<4 / 3 - x := by linarith
    refine ⟨by nlinarith only [eq, mul_nonneg (sq_nonneg (x - 1 / 3)) pos.le], ?_, ?_⟩
    · intro hit; by_contra no; have strict := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr no)) pos
      linarith only [eq, hit, strict]
    · rintro rfl; norm_num
  have bound : receipts g e≤2 / 25 ∧ (receipts g e=2 / 25 → g=2 / 5 ∧ e=1 / 5) := by
    by_cases small : a≤2 / 3
    · have gap : 2 / 25 - receipts g e=
          (a - 2 / 5) ^ 2 * (1 / 2 - 5 * a / 8) + a * (e - a / 2) ^ 2 / 2 := by
        rw [rev]; have eq : g=1 - a - e := by linarith only [mass]
        rw [eq]; ring
      have scale : 0<1 / 2 - 5 * a / 8 := by linarith only [small]
      have l := mul_nonneg (sq_nonneg (a - 2 / 5)) scale.le
      have r := mul_nonneg ap.le (sq_nonneg (e - a / 2))
      refine ⟨by linarith only [gap, l, r], ?_⟩; intro z
      have left : a=2 / 5 := by
        by_contra no
        linarith only [gap, z, r, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr no)) scale]
      have right : e=a / 2 := by
        by_contra no; linarith only [gap, z, l, mul_pos ap (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
      exact ⟨by linarith only [mass, left, right], by linarith only [left, right]⟩
    · have diff : (1 - a) * a ^ 2 / 2 - receipts g e=a * g * (3 * a - 2 + g) / 2 := by
        rw [rev]; have eq : e=1 - a - g := by linarith only [mass]
        rw [eq]; ring
      have cap := (mono (1 - a) (by linarith only [ap])).1
      have pos := mul_nonneg (mul_nonneg ap.le ng) (show 0≤3 * a - 2 + g by linarith)
      exact ⟨by nlinarith only [diff, pos, cap], fun h => by nlinarith only [h, diff, pos, cap]⟩
  refine ⟨bound.1,⟨bound.2, correct⟩, ?_, ?_⟩
  · rintro rfl; have rel : g=1 - a := by linarith only [mass]
    have eq : receipts g 0=a * (1 - a) ^ 2 / 2 := by rw [rev, rel]; ring
    rw [eq]; have pack := mono a (by linarith only [mass, ng, ne])
    exact ⟨pack.1, pack.2.trans (by constructor <;> intro h <;> linarith only [rel, h])⟩
  · rintro rfl; have rel : a=1 - e := by linarith only [mass]
    have eq : receipts 0 e=e * (1 - e) ^ 2 / 2 := by rw [rev, rel]; ring
    rw [eq]; exact mono e (by linarith only [rel, ap])

end MathlibExt.GameTheory.QuoteLockTwoCharges
