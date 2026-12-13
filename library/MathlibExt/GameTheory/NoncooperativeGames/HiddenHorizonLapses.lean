/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Equal expected initial horizons with arbitrary future cooperation incentives -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HiddenHorizonLapses
open Filter

/-- **Expected cooperative receipts from a truncated interaction.** At date $n$ the
player receives one if the relationship is intact, after which it survives with
conditional probability $p(n)$. At a cooperative date the alternative is an immediate
lump sum of $13/4$, ending all positive receipts. The second natural argument is the
number of rounds still counted, including the current one; with zero rounds the receipt
is zero. Future survival is conditional on reaching the relevant date.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, describes a trigger
strategy. The random stopping rule and the deviation comparison are defined here. -/
def receipts (p : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + p n * receipts p (n + 1) k

/-- **The expected horizon at entry does not restrict the pattern of later temptations.**
For every prescribed set of future dates there is a random horizon with conditional
survival probabilities between $4/7$ and $5/6$. Expected cooperative receipts at entry
are always $13/4$. At subsequent dates in the prescribed set the immediate defection
payment strictly beats the continuation; at every other future date staying strictly
wins. The claimed continuation values are limits of actual finite-horizon expectations,
with a date-independent truncation bound. This identifies one-step temptations, not an
equilibrium in which agents cooperate even on the dates where it is unprofitable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, gives a permanent
trigger. The inverse construction of date-dependent cooperation incentives is proved here. -/
theorem pattern (A : Set ℕ) : ∃ (p V : ℕ → ℝ),
    (∀ n, p n ∈ Set.Icc (4 / 7) (5 / 6)) ∧ V 0=13 / 4 ∧
      (∀ n, Filter.Tendsto (receipts p n) atTop (nhds (V n))) ∧
      (∀ n k, 0≤V n - receipts p n k ∧ V n - receipts p n k ≤ (7 / 2) * (5 / 6 : ℝ) ^ k) ∧
      (∀ n, n ∈ A ↔ V (n + 1)<13 / 4) ∧ ∀ n, n ∉ A ↔ 13 / 4<V (n + 1) := by
  classical
  let V : ℕ → ℝ := fun n => match n with
    | 0 => 13 / 4
    | k + 1 => if k ∈ A then 3 else 7 / 2
  let p := fun n => (V n - 1) / V (n + 1)
  have val n : V n ∈ Set.Icc 3 (7 / 2) := by
    cases n with
    | zero => norm_num [V]
    | succ k => dsimp [V]; split <;> norm_num
  have positive n : 0<V n := by linarith only [(val n).1]
  have bounds n : p n ∈ Set.Icc (4 / 7) (5 / 6) := by
    constructor
    · apply (le_div_iff₀ (positive (n + 1))).2; linarith only [(val n).1, (val (n + 1)).2]
    · apply (div_le_iff₀ (positive (n + 1))).2; linarith only [(val n).2, (val (n + 1)).1]
  have bell n : p n * V (n + 1)=V n - 1 := div_mul_cancel₀ _ (positive (n + 1)).ne'
  have error k n : 0≤V n - receipts p n k ∧ V n - receipts p n k≤(7 / 2) * (5 / 6 : ℝ) ^ k := by
    induction k generalizing n with
    | zero => simpa [receipts] using And.intro (positive n).le (val n).2
    | succ k ih =>
      have diff : V n - receipts p n (k + 1)=p n * (V (n + 1) - receipts p (n + 1) k) := by
        rw [receipts]; linarith only [bell n]
      rw [diff]; have nn : 0≤p n := by linarith only [(bounds n).1]
      refine ⟨mul_nonneg nn (ih (n + 1)).1, ?_⟩
      calc p n * (V (n + 1) - receipts p (n + 1) k) ≤ (5 / 6) * ((7 / 2) * (5 / 6 : ℝ) ^ k) :=
            mul_le_mul (bounds n).2 (ih (n + 1)).2 (ih (n + 1)).1 (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  refine ⟨p, V, bounds, rfl, ?_, fun n k => error k n, ?_, ?_⟩
  · intro n; have geo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤5 / 6)
        (by norm_num : (5 / 6 : ℝ)<1)
    have bound := tendsto_const_nhds (x := (7 / 2 : ℝ)) |>.mul geo
    have lim : Tendsto (fun k => V n - receipts p n k) atTop (nhds 0) :=
      squeeze_zero (fun k => (error k n).1) (fun k => (error k n).2) (by simpa using bound)
    simpa using (tendsto_const_nhds (x := V n)).sub lim
  · intro n; by_cases h : n ∈ A <;> norm_num [V, h]
  · intro n; by_cases h : n ∈ A <;> norm_num [V, h]

end MathlibExt.GameTheory.HiddenHorizonLapses
