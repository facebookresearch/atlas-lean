/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Prepaid appointments usable on either date -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledAppointmentCredits

/-- **Revenue from selling one transferable appointment credit and an upgrade.**
Types $z$ are uniform on $[0,1]$. Given $z$, the buyer needs one appointment independently
on each of two dates with probability $z$ per date. A filled appointment is worth one.
Before the dates one pooled credit is worth $2z-z^2$ and the second adds $z^2$.
For purchase cutoffs $0≤a≤b≤1$, charge $2a-a^2$ to enter and $b^2$ extra to upgrade.
The first charge is paid above $a$, the second above $b$. Coincident cutoffs describe a
bundle with no one-credit buyers, including zero sales at one. Outside this cutoff range,
`receipts` is only a polynomial.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns choice
comparisons. The two visit opportunities and transferable credit menu are specified here. -/
def receipts (a b : ℝ) := (2 * a - a ^ 2) * (1 - a) + b ^ 2 * (1 - b)

/-- **The best transferable credit menu charges two thirds to enter and four ninths to upgrade.**
Among cutoffs $0≤a≤b≤1$, enrollment and upgrade cutoffs are uniquely
$1-1/\sqrt3$ and $2/3$. The revenue gain over the best bundle-only menu is
$2/(3\sqrt3)+4/27-1/2$, strictly positive. With only a bundle, one half is the
unique optimal cutoff. At the menu optimum a positive interval buys exactly one
credit; comparing the two formats does not assume all customers buy the upgrade.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the payoff
context. The cutoffs, cash charges and bundle comparison are derived here. -/
theorem pricing : let r := 1 / Real.sqrt 3; let a := 1 - r; let b : ℝ := 2 / 3
    0<a ∧ a<b ∧ 2 * a - a ^ 2=2 / 3 ∧ b ^ 2=4 / 9 ∧ receipts a b=2 * r / 3 + 4 / 27 ∧
      (∀ x y : ℝ, 0≤x → x≤y → y≤1 → receipts x y≤receipts a b ∧
        (receipts x y=receipts a b ↔ x=a ∧ y=b)) ∧
      (∀ t : ℝ, receipts t t≤1 / 2 ∧ (receipts t t=1 / 2 ↔ t=1 / 2)) ∧ 1 / 2<receipts a b := by
  intro r a b; have root := Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)
  have rp : 0<r := one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have sq : r ^ 2=1 / 3 := by dsimp [r]; rw [div_pow, root]; norm_num
  have less : r<1 := by nlinarith only [sq, sq_nonneg (r - 1)]
  have large : 5 / 9<r := by
    by_contra no
    nlinarith only [sq, mul_nonneg (sub_nonneg.mpr (not_lt.mp no)) (show 0≤5 / 9 + r by linarith)]
  have cost : 2 * a - a ^ 2=2 / 3 := by dsimp [a]; nlinarith only [sq]
  have val : receipts a b=2 * r / 3 + 4 / 27 := by
    dsimp [receipts]; rw [cost]; dsimp [a, b]; ring
  refine ⟨sub_pos.mpr less, by dsimp [a, b]; linarith, cost,
    by norm_num [b], val, ?_, ?_, by linarith⟩
  · intro x y nx xy yy
    have gap : receipts a b - receipts x y=
        (x - a) ^ 2 * (1 + 2 * r - x) + (y - b) ^ 2 * (y + 1 / 3) := by
      dsimp [receipts, a, b]
      nlinarith only [sq, congrArg (fun z : ℝ => z * x) sq,
        congrArg (fun z : ℝ => z * r) sq]
    have c1 : 0<1 + 2 * r - x := by linarith
    have c2 : 0<y + 1 / 3 := by linarith
    have g1 := mul_nonneg (sq_nonneg (x - a)) c1.le; have g2 := mul_nonneg (sq_nonneg (y - b)) c2.le
    refine ⟨by linarith only [gap, g1, g2], ?_, ?_⟩
    · intro eq; constructor
      · by_contra no
        nlinarith only [gap, eq, g2, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr no)) c1]
      · by_contra no
        nlinarith only [gap, eq, g1, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr no)) c2]
    · rintro ⟨rfl, rfl⟩; rfl
  · intro t; dsimp [receipts]; refine ⟨by nlinarith only [sq_nonneg (t - 1 / 2)], ?_, ?_⟩
    · intro eq; nlinarith only [eq, sq_nonneg (t - 1 / 2)]
    · rintro rfl; norm_num

end MathlibExt.GameTheory.PooledAppointmentCredits
