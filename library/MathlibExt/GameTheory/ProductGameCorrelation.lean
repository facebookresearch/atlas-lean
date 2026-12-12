/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Correlation penalties in simultaneous multiplicative payoff games -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ProductGameCorrelation

open Finset

/-- **Return from coupling two binary moves.** Fix the probability $p$ of one on the first
board and $q$ on the second. Write $z$ for the probability of two ones minus $pq$. The
four joint probabilities, in order $11,10,01,00$, are $pq+z,p(1-q)-z,(1-p)q-z$ and
$(1-p)(1-q)+z$. The reward is the expectation of the product of the two board payoffs, with
first-board payoffs $a,b$ and second-board payoffs $c,d$, each in the order one, zero. These
expressions have their probabilistic interpretation when $p,q∈[0,1]$ and all four probabilities are
nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.2, p. 143, gives a joint action
law. The coupled two-board reward is defined here. -/
def reward (p q z a b c d : ℝ) :=
  (p * q + z) * a * c + (p * (1 - q) - z) * a * d + ((1 - p) * q - z) * b * c+
    ((1 - p) * (1 - q) + z) * b * d

/-- **Sharp security loss at fixed equalizing marginals.** Suppose that for every pure
column on each board the marginal row strategy gives the respective equal payoff $U,V$.
Let $a,b$ be the smallest and largest difference between first-board row payoffs across
columns, and $c,d$ the corresponding second-board extremes. If $a,c<0<b,d$, a positive
correlation parameter $z$ lowers the worst joint payoff, the minimum reward over pure column
pairs, by $z\max(-ad,-bc)$; a negative one lowers it by $(-z)\max(ac,bd)$. Both extrema are attained
by pure column pairs. Independence is therefore the only coupling of these marginals securing at
least $UV$. The statement does not assert uniqueness of optimal marginals in the product game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.3.1, p. 37, gives finite zero-sum
minimax. The fixed-marginal correlation penalty is proved here. -/
theorem security {I J : Type*} (A B : I → ℝ) (C D : J → ℝ) (p q z U V : ℝ)
    (row : ∀ i, p * A i + (1 - p) * B i = U) (col : ∀ j, q * C j + (1 - q) * D j = V)
    (lo hi : I) (low high : J) : let g := fun i => A i - B i; let f := fun j => C j - D j
    (∀ i, g lo ≤ g i ∧ g i ≤ g hi) → (∀ j, f low ≤ f j ∧ f j ≤ f high) →
    g lo < 0 → 0 < g hi → f low < 0 → 0 < f high →
    let R := fun i j => reward p q z (A i) (B i) (C j) (D j)
    let risk := if 0 ≤ z then z * min (g lo * f high) (g hi * f low)
      else z * max (g lo * f low) (g hi * f high)
    IsLeast {s : ℝ | ∃ i j, s=R i j} (U * V + risk) ∧ ((∀ i j, U * V ≤ R i j) ↔ z=0) := by
  intro g f gb fb gl gh fl fh R risk
  have id (i j) : R i j=U * V + z * (g i * f j) := by
    rw [← row i,← col j]; dsimp [R, reward, g, f]; ring
  have limits (i j) : min (g lo * f high) (g hi * f low) ≤ g i * f j ∧
      g i * f j ≤ max (g lo * f low) (g hi * f high) := by
    obtain ⟨g₁, g₂⟩ := gb i; obtain ⟨f₁, f₂⟩ := fb j
    rcases le_total 0 (g i) with h | h
    · exact ⟨(min_le_right ..).trans ((mul_le_mul_of_nonpos_right g₂ fl.le).trans
        (mul_le_mul_of_nonneg_left f₁ h)), (mul_le_mul_of_nonneg_left f₂ h).trans
        ((mul_le_mul_of_nonneg_right g₂ fh.le).trans (le_max_right ..))⟩
    · exact ⟨(min_le_left ..).trans ((mul_le_mul_of_nonneg_right g₁ fh.le).trans
        (mul_le_mul_of_nonpos_left f₂ h)), (mul_le_mul_of_nonpos_left f₁ h).trans
        ((mul_le_mul_of_nonpos_right g₁ fl.le).trans (le_max_left ..))⟩
  constructor
  · constructor
    · dsimp [risk]; split_ifs with nz
      · rcases le_total (g lo * f high) (g hi * f low) with le|le
        · exact ⟨lo, high, by rw [id, min_eq_left le]⟩
        · exact ⟨hi, low, by rw [id, min_eq_right le]⟩
      · rcases le_total (g lo * f low) (g hi * f high) with le|le
        · exact ⟨hi, high, by rw [id, max_eq_right le]⟩
        · exact ⟨lo, low, by rw [id, max_eq_left le]⟩
    · rintro _ ⟨i, j, rfl⟩; rw [id]; apply add_le_add_right; dsimp [risk]; split_ifs with nz
      · exact mul_le_mul_of_nonneg_left (limits i j).1 nz
      · exact mul_le_mul_of_nonpos_left (limits i j).2 (le_of_not_ge nz)
  · constructor
    · intro all; rcases lt_trichotomy z 0 with neg|zero|pos
      · have e := all hi high; rw [id] at e; linarith [mul_neg_of_neg_of_pos neg (mul_pos gh fh)]
      · exact zero
      · have e := all lo high; rw [id] at e
        linarith [mul_neg_of_pos_of_neg pos (mul_neg_of_neg_of_pos gl fh)]
    · rintro rfl; intro i j; rw [id]; simp

end MathlibExt.GameTheory.ProductGameCorrelation
