/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Exit from a recurring contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PeriodicExitRight
open Finset

/-- **Payoff from exiting a periodic contract.** A cycle has $n>0$ phases and per-phase
discount factor $b$ strictly between zero and one. Continuing through phase $j$ pays $r_j$
at that phase's start. An irreversible exit at that start instead pays $x_j$, without the
phase reward. An exit date is given by the number of complete cycles already worked and
the zero-based phase of exit in the next cycle. The continuation contract does not end
automatically after any finite number of cycles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, introduces discounted repeated
rewards. The fixed-cycle participation and exit payoff is defined here. -/
def payout (n : ℕ) (b : ℝ) (r x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => (∑ i ∈ range j, b ^ i * r i) + b ^ j * x j
  | m + 1, j => (∑ i ∈ range n, b ^ i * r i) + b ^ n * payout n b r x m j

/-- **Value and all optimal dates of a periodic exit right.** Write $C$ for the discounted
sum of one full cycle's rewards, $W=C/(1-b^n)$ for the value of never exiting, and $H$ for
the largest exit payoff among first-cycle dates. The best achievable payoff is $\max(W,H)$.
A finite date is optimal exactly when its first-cycle counterpart attains $H$, $W≤H$, and
either no complete cycle has elapsed or $W=H$. In particular, if $W>H$ every finite exit
is strictly worse than never exiting, even when its payoff approaches $W$ as the number of
cycles grows. The outside payments and rewards may be negative or tied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, treats discounted play. The
periodic exit value and the equality cases for delayed exits are proved here. -/
theorem best (n : ℕ) (pn : 0 < n) (b : ℝ) (disc : b ∈ Set.Ioo 0 1) (r x : ℕ → ℝ) :
    let a := b ^ n; let C := ∑ i ∈ range n, b ^ i * r i; let W := C / (1 - a)
    let pay := payout n b r x
    let H := (range n).sup' (nonempty_range_iff.mpr pn.ne') (pay 0)
    let values := {y | y=W ∨ ∃ m j, j < n ∧ y=pay m j}
    IsGreatest values (max W H) ∧
      (∀ m j, pay m j=W + a ^ m * (pay 0 j - W)) ∧
      ∀ m j, j < n → (pay m j=max W H ↔ pay 0 j=H ∧ W ≤ H ∧ (m=0 ∨ W=H)) := by
  intro a C W pay H values
  have pa : 0 < a := pow_pos disc.1 _
  have la : a < 1 := pow_lt_one₀ disc.1.le disc.2 pn.ne'
  have fixed : W=C + a * W := by
    have h := div_mul_cancel₀ C (sub_pos.mpr la).ne'
    change W * (1 - a)=C at h; linarith
  have identity m j : pay m j=W + a ^ m * (pay 0 j - W) := by
    induction m with
    | zero => ring_nf
    | succ m ih => change C + a * pay m j=_; rw [ih, pow_succ]; linear_combination -fixed
  have upper m j (hj : j < n) : pay m j ≤ max W H := by
    have lb : pay 0 j ≤ H := le_sup' (pay 0) (mem_range.mpr hj)
    have a0 := pow_pos pa m; have a1 := pow_le_one₀ pa.le la.le (n := m)
    rw [identity]; rcases le_total (pay 0 j) W with below|above
    · apply le_trans _ (le_max_left ..)
      linarith [mul_nonpos_of_nonneg_of_nonpos a0.le (sub_nonpos.mpr below)]
    · apply le_trans _ (lb.trans (le_max_right ..))
      linarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr above)]
  obtain ⟨k, mem, eq⟩ := exists_mem_eq_sup' (s := range n) (nonempty_range_iff.mpr pn.ne') (pay 0)
  refine ⟨⟨?_, ?_⟩, identity, ?_⟩
  · rcases le_total W H with le|le
    · exact Or.inr ⟨0, k, mem_range.mp mem, (max_eq_right le).trans eq⟩
    · exact Or.inl (max_eq_left le)
  · rintro _ (rfl|⟨m, j, hj, rfl⟩)
    · exact le_max_left ..
    · exact upper m j hj
  · intro m j hj; have lb : pay 0 j ≤ H := le_sup' (pay 0) (mem_range.mpr hj)
    have a0 := pow_pos pa m
    constructor
    · intro eq; have A : W ≤ pay m j := (le_max_left ..).trans_eq eq.symm
      have B : H ≤ pay m j := (le_max_right ..).trans_eq eq.symm
      rw [identity] at A B
      have high : W ≤ pay 0 j := by
        by_contra! bad; linarith [mul_neg_of_pos_of_neg a0 (sub_neg.mpr bad)]
      have sm := pow_le_one₀ pa.le la.le (n := m)
      have h := mul_nonneg (sub_nonneg.mpr sm) (sub_nonneg.mpr high)
      have e : pay 0 j=H := by linarith
      refine ⟨e, high.trans_eq e, ?_⟩; by_cases z : m=0
      · exact Or.inl z
      · right; have sl := pow_lt_one₀ pa.le la z
        by_contra neq; have strict := (high.trans lb).lt_of_ne neq
        rw [e] at B; linarith [mul_pos (sub_pos.mpr sl) (sub_pos.mpr strict)]
    · rintro ⟨e, le, rfl|eq⟩
      · rw [max_eq_right le, e]
      · rw [identity, e, eq, sub_self, mul_zero, add_zero, max_self]

end MathlibExt.GameTheory.PeriodicExitRight
