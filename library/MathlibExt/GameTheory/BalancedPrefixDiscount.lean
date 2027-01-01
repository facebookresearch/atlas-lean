/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Discounted returns with bounded balanced prefixes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BalancedPrefixDiscount

open Finset

/-- **Weighted value of a prefix balance path.** Write $P(k)$ for the cumulative payoff
increment after $k$ stages. Stage $k$, starting at zero, pays $P(k+1)-P(k)$. Its weight
is $w(k)$. Geometric discounting takes $w(k)=d^k$, optionally with the same positive
normalization on all weights. No terminal continuation payoff is included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4, equation (6.2), p. 129, weights successive
stage rewards geometrically. This finite prefix-value convention is defined here. -/
def value (n : ℕ) (w P : ℕ → ℝ) := ∑ k ∈ range n, w k * (P (k + 1) - P k)

private theorem parts (n : ℕ) (w P : ℕ → ℝ) : value n w P =
    (∑ k ∈ range n, (w k - w (k + 1)) * P (k + 1)) + w n * P n - w 0 * P 0 := by
  induction n with
  | zero => simp [value]
  | succ n ih => dsimp [value] at *; rw [sum_range_succ, sum_range_succ]; linarith

private theorem distance {P : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (step : ∀ k < n, |P (k + 1) - P k| ≤ L) (a m : ℕ) (last : a + m ≤ n) :
    |P (a + m) - P a| ≤ (m : ℝ) * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := step (a + m) (by omega); have u := ih (by omega)
    rw [Nat.cast_succ, add_mul, one_mul]; have eq : a + (m + 1)=a + m + 1 := by omega
    rw [eq]; exact (abs_sub_le ..).trans (add_le_add h u) |>.trans_eq (add_comm ..)

/-- **Sharp balance-band envelope for decreasing weights.** Suppose $P(0)=P(n)=0$,
$|P(k)|≤B$ throughout the horizon, and each stage payoff has absolute value at most $L$,
where $B,L≥0$. For any nonincreasing weights, the largest possible weighted value is the
sum over $k=0,\ldots,n-1$ of $(w_k-w_{k+1})H(k+1)$, where
$H(j)=\min(B,Lj,L(n-j))$ for $0≤j≤n$. The path $H$ itself attains this value for every
such weight sequence simultaneously. The least is its negative, attained by $-H$. This
includes horizons zero and one and weight sequences with ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (6.2), p. 129, gives discounted payoffs.
The balance-constrained extrema and their common attaining paths are proved here. -/
theorem envelope (n : ℕ) (L B : ℝ) (l : 0 ≤ L) (b : 0 ≤ B) (w : ℕ → ℝ) (dec : Antitone w) :
    let H := fun k : ℕ => min B (min ((k : ℝ) * L) (((n : ℝ) - k) * L))
    let fits := fun P : ℕ → ℝ => P 0=0 ∧ P n=0 ∧ (∀ k ≤ n, |P k| ≤ B) ∧
      ∀ k < n, |P (k + 1) - P k| ≤ L
    let E := ∑ k ∈ range n, (w k - w (k + 1)) * H (k + 1)
    fits H ∧ value n w H=E ∧ IsGreatest {z : ℝ | ∃ P, fits P ∧ value n w P=z} E ∧
      IsLeast {z : ℝ | ∃ P, fits P ∧ value n w P=z} (-E) := by
  intro H fits E
  have start : H 0=0 := by dsimp [H]; simp [b, mul_nonneg (Nat.cast_nonneg n) l]
  have stop : H n=0 := by dsimp [H]; simp [b, mul_nonneg (Nat.cast_nonneg n) l]
  have f : fits H := by
    refine ⟨start, stop, ?_, ?_⟩
    · intro k hk; have le : (k : ℝ) ≤ n := by exact_mod_cast hk
      have z : 0 ≤ H k := le_min b (le_min (by positivity) (mul_nonneg (sub_nonneg.mpr le) l))
      rw [abs_of_nonneg z]; exact min_le_left ..
    · intro k _; dsimp [H]; rw [Nat.cast_succ]; simp only [min_def, abs_le]; split_ifs <;>
        constructor <;> linarith
  have upper (P : ℕ → ℝ) (ok : fits P) (j : ℕ) (hj : j ≤ n) : P j ≤ H j := by
    obtain ⟨s, t, band, step⟩ := ok; have left := distance step 0 j (by omega)
    have right := distance step j (n - j) (by omega)
    rw [Nat.zero_add, s, sub_zero] at left
    rw [Nat.add_sub_of_le hj, t, zero_sub, abs_neg, Nat.cast_sub hj] at right
    exact le_min ((abs_le.mp (band j hj)).2) (le_min (abs_le.mp left).2 (abs_le.mp right).2)
  have formula (P : ℕ → ℝ) (ok : fits P) : value n w P =
      ∑ k ∈ range n, (w k - w (k + 1)) * P (k + 1) := by
    rw [parts, ok.1, ok.2.1]; ring
  have max (P : ℕ → ℝ) (ok : fits P) : value n w P ≤ E := by
    rw [formula P ok]; apply sum_le_sum; intro k hk
    exact mul_le_mul_of_nonneg_left (upper P ok _ (mem_range.mp hk))
      (sub_nonneg.mpr (dec (by omega)))
  have neg (P : ℕ → ℝ) (ok : fits P) : fits (-P) := by
    obtain ⟨s, t, band, step⟩ := ok
    refine ⟨by simp [s], by simp [t], ?_, ?_⟩
    · intro k hk; simpa using band k hk
    · intro k hk; change |-(P (k + 1)) - -(P k)| ≤ L
      rw [neg_sub_neg, abs_sub_comm]; exact step k hk
  have flip (P : ℕ → ℝ) : value n w (-P) = -value n w P := by
    dsimp [value]; rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
  have hit := formula H f
  refine ⟨f, hit,⟨⟨H, f, hit⟩, ?_⟩,⟨⟨-H, neg H f, by rw [flip, hit]⟩, ?_⟩⟩
  · rintro _ ⟨P, ok, rfl⟩; exact max P ok
  · rintro _ ⟨P, ok, rfl⟩; have u := max (-P) (neg P ok); rw [flip] at u; linarith

end MathlibExt.GameTheory.BalancedPrefixDiscount
