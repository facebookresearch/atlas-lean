/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A two-date durable sale without commitment to the clearance price -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DurableGoodWaiting

/-- **Date-one advantage over waiting for clearance.** A unit mass of risk-neutral
buyers has unit density of values on $[0,1]$. Each can consume one unit. Price $p$ gives
value $v-p$ now; waiting for price $s$ gives the positive part of $v-s$, discounted by
$b$. The seller has zero cost and discounts its date-two receipts by $d$. Conditional on
values below cutoff $k$ waiting, take the usual linear-demand clearance price $k/2$
as given. No static optimal-pricing assertion is part of this model.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.6.1, p. 280, discusses posted-price
revenue. Strategic delay and the two-date market are specified here. -/
def early (b p s v : ℝ) := v - p - b * max 0 (v - s)

/-- **Unique interior cutoff when the clearance seller can reprice.** Assume $0<b<1$
and $0<d<1$. Given the date-two quote $k/2$ for a residual cutoff $0≤k≤1$, a first-date
price $p$ makes the cutoff buyer indifferent if and only if $p=ak$ with $a=1-b/2$. At that
price, a buyer with value $v\in[0,1]$ strictly prefers early purchase if and only if $v>k$,
and is indifferent if and only if $v=k$.
The initial seller's discounted revenue is maximized only at $K=a/(2a-d/2)$, strictly
between zero and one. The cash prices are $aK$ and $K/2$. Moving to another cutoff $k$
loses exactly $(a-d/4)(k-K)^2$. These statements concern cutoff policies, not
unrestricted strategy profiles or an infinite-horizon Coase conjecture.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.6.1, p. 280, considers posted-price
benchmarks. Taking the clearance quote as given, the induced optimum is derived here. -/
theorem prices (b d : ℝ) (buy : b ∈ Set.Ioo 0 1) (sell : d ∈ Set.Ioo 0 1) :
    let a := 1 - b / 2; let H := a - d / 4; let K := a / (2 * H)
    let rev := fun k : ℝ => a * k * (1 - k) + d * (k / 2) * (k / 2)
    (∀ k ∈ Set.Icc (0 : ℝ) 1,∀ p : ℝ, early b p (k / 2) k=0 ↔ p=a * k) ∧
      (∀ k ∈ Set.Icc (0 : ℝ) 1,∀ v ∈ Set.Icc (0 : ℝ) 1,
        (0 < early b (a * k) (k / 2) v ↔ k < v) ∧ (0=early b (a * k) (k / 2) v ↔ k=v)) ∧
      K ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ k, rev K - rev k=H * (k - K) ^ 2) ∧
      ∀ k ∈ Set.Icc (0 : ℝ) 1, rev k ≤ rev K ∧ (rev k=rev K ↔ k=K) := by
  intro a H K rev
  have curv : 0 < H := by dsimp [H, a]; linarith [buy.2, sell.2]
  have ap : 0 < a := by dsimp [a]; linarith [buy.2]
  have kval : K * (2 * H)=a := div_mul_cancel₀ _ (by positivity)
  have box : K ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos ap (by positivity), (div_lt_one (by positivity)).2 ?_⟩; dsimp [H, a]
    linarith [buy.2, sell.2]
  have loss k : rev K - rev k=H * (k - K) ^ 2 := by
    dsimp [rev, H] at kval ⊢; linear_combination (k - K) * kval
  refine ⟨?_, ?_, box, loss, ?_⟩
  · intro k hk p; dsimp [early, a]; rw [max_eq_right (by linarith [hk.1] : 0 ≤ k - k / 2)]
    constructor <;> intro z <;> linarith only [z]
  · intro k hk v _; dsimp [early, a]; rcases le_or_gt (k / 2) v with ge|lo
    · rw [max_eq_right (sub_nonneg.mpr ge)]
      have eq : v - (1 - b / 2) * k - b * (v - k / 2)=(1 - b) * (v - k) := by ring
      rw [eq, mul_pos_iff_of_pos_left (sub_pos.mpr buy.2), sub_pos, eq_comm, mul_eq_zero,
        or_iff_right (sub_pos.mpr buy.2).ne', sub_eq_zero]; tauto
    · rw [max_eq_left (sub_nonpos.mpr lo.le)]
      have z := mul_nonneg (sub_nonneg.mpr buy.2.le) hk.1
      constructor <;> constructor <;> intro h <;> nlinarith only [lo, z, hk.1, h]
  · intro k _; have l := loss k
    refine ⟨by linarith only [l, mul_nonneg curv.le (sq_nonneg (k - K))], ?_⟩
    constructor
    · intro eq; by_contra ne
      nlinarith only [l, eq, mul_pos curv (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl

end MathlibExt.GameTheory.DurableGoodWaiting
