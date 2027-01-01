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

/-! # Minimax trade coverage for a finite line of posted prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TradeWindowCoverage

open Finset

/-- **Probability of trade at a posted grid price.** Partition $mk$ consecutive price levels
into $m$ blocks of $k$ levels each, numbering from zero. At a price drawn from a joint
lottery over the block and its within-block position, the buyer and seller trade exactly
when the price index lies between their two reservation indices, inclusively. Thus each
fixed acceptable window is an interval of integers. Explicitly, `coverage p a b` sums the
real weights $p_{i,j}$ over the grid points whose index $ik+j$ satisfies $a\le ik+j\le b$; it
is a trade probability when the weights are nonnegative and sum to one, which the definition
does not require.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, poses a bilateral
trade and VCG question. The posted-price window criterion used here is a separate model. -/
def coverage {m k : ℕ} (p : Fin m → Fin k → ℝ) (a b : ℕ) :=
  ∑ i,∑ j, if a ≤ i.val * k + j.val ∧ i.val * k + j.val ≤ b then p i j else 0

private theorem block {m k : ℕ} (hk : 0 < k) (p : Fin m → Fin k → ℝ) (i : Fin m) :
    coverage p (i.val * k) (i.val * k + (k - 1)) = ∑ j, p i j := by
  unfold coverage; rw [sum_eq_single i]
  · apply sum_congr rfl; intro j _; exact ite_eq_left ⟨by omega, by omega⟩
  · intro u _ ne; apply sum_eq_zero; intro j _; apply ite_eq_right; intro h
    rcases lt_or_gt_of_ne ne with lt|gt
    · have e := Nat.mul_le_mul_right k (show u.val + 1 ≤ i.val from lt)
      rw [Nat.add_mul] at e; simp only [Nat.one_mul] at e; omega
    · have e := Nat.mul_le_mul_right k (show i.val + 1 ≤ u.val from gt)
      rw [Nat.add_mul] at e; simp only [Nat.one_mul] at e; omega
  · simp

/-- **Optimal trade probability under a guaranteed window width.** Assume $m,k>0$ and that
the acceptable interval within the $mk$ grid prices contains at least $k$ levels. Among
all lotteries on the prices, the greatest lower guarantee on trade probability is $1/m$.
One optimal lottery selects each of the $m$ block endpoints with equal probability. For the
converse, the $m$ disjoint block windows all qualify and their trade probabilities sum to one.
No randomness or distributional assumption on valuations is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 15.1, pp. 284–285, asks about efficient
trade and VCG prices. The minimax coverage, endpoint lottery and matching upper bound for
fixed-width grid windows are proved here, not stated as a solution to that exercise. -/
theorem optimal (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    let Safe := fun (p : Fin m → Fin k → ℝ) (t : ℝ) =>
      ∀ a b : ℕ, b < m * k → a + (k - 1) ≤ b → t ≤ coverage p a b
    IsGreatest {t : ℝ | ∃ p : Fin m → Fin k → ℝ, (∀ i j, 0 ≤ p i j) ∧
      (∑ i,∑ j, p i j) = 1 ∧ Safe p t} (1 / (m : ℝ)) := by
  intro Safe; let last : Fin k := ⟨k - 1, by omega⟩
  let p := fun (_ : Fin m) (j : Fin k) => if j=last then 1 / (m : ℝ) else 0
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have nn (i j) : 0 ≤ p i j := by dsimp [p]; split_ifs <;> positivity
  constructor
  · refine ⟨p, nn, ?_, ?_⟩
    · simp [p, mpos.ne']
    · intro a b bound width
      have small : a / k < m := (Nat.div_lt_iff_lt_mul hk).2 (by omega)
      let i : Fin m := ⟨a / k, small⟩
      have eq := Nat.mod_add_div a k; rw [Nat.mul_comm k (a / k)] at eq
      have fits : a ≤ i.val * k + last.val ∧ i.val * k + last.val ≤ b := by
        dsimp [i, last]; have rem := Nat.mod_lt a hk; omega
      unfold coverage
      let f := fun (u : Fin m) (j : Fin k) =>
        if a ≤ u.val * k + j.val ∧ u.val * k + j.val ≤ b then p u j else 0
      have fn u j : 0 ≤ f u j := by dsimp [f]; split_ifs <;> simp [nn]
      have h₁ := single_le_sum (s := univ) (fun j _ => fn i j) (mem_univ last)
      have h₂ := single_le_sum (s := univ)
        (fun u _ => sum_nonneg (s := univ) fun j _ => fn u j) (mem_univ i)
      have el : f i last = 1 / (m : ℝ) := by simp [f, p, fits]
      rw [← el]; exact h₁.trans h₂
  · rintro t ⟨q, _, mass, safe⟩; apply (le_div_iff₀ mpos).2
    have cap (i : Fin m) : t ≤ ∑ j, q i j := by
      rw [← block hk q i]; apply safe
      · have le := Nat.mul_le_mul_right k (show i.val + 1 ≤ m from i.isLt)
        rw [Nat.add_mul, Nat.one_mul] at le; omega
      · rfl
    have h := sum_le_sum (s := univ) (fun i _ => cap i); simpa [mass, mul_comm] using h

end MathlibExt.GameTheory.TradeWindowCoverage
