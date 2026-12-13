/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Variation in the division of a joint filing bill -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JointFilingAmplitude

/-- **Both partners accept a share of the joint bill.** In a state with a positive
income total, let $r$ be the first partner's fraction of income. In the chosen units,
separate tax bills equal the squares of the respective incomes. A joint filing costs
$g$ times the square of total income. Divide throughout by squared total income: at
first-partner share $s$ the two actual charges are $gs$ and $g(1-s)$. Each may keep
its separate filing, and equality suffices for consent. Shares lie between zero and one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint
and individual payoffs. The tax schedules and voluntary division are specified here. -/
def consent (g r s : ℝ) := s ∈ Set.Icc 0 1 ∧ g * s≤r ^ 2 ∧ g * (1 - s)≤(1 - r) ^ 2

/-- **The range needed to share joint tax savings is pinned by opposite income extremes.**
On a nonempty state space choose any income fractions in $[0,1]$ and a common
joint rate $0<g≤1/2$. Specify a state $a$ of least first-partner fraction and a state
$b$ of greatest fraction, allowing ties and equality. For any proposed real
bound on the variation of the first partner's share, simultaneous consent in every
state is possible exactly when the bound reaches the positive part of one minus
$[r_a^2+(1-r_b)^2]/g$. Variation bounds the difference between shares in every pair
of states. In particular even pooling at a rate below one half can require shares
arbitrarily close to zero in one state and one in another; common tax savings alone
do not guarantee that a single constant split will work.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns joint value.
The variation forced by individual participation across states is derived here. -/
theorem rangeNeeded {I : Type*} (a b : I) (r : I → ℝ) (g : ℝ)
    (rate : g ∈ Set.Ioc 0 (1 / 2)) (range : ∀ i, r i ∈ Set.Icc 0 1)
    (ends : ∀ i, r a ≤ r i ∧ r i ≤ r b) :
    let K := max 0 (1 - ((r a) ^ 2 + (1 - r b) ^ 2) / g)
    ∀ d : ℝ, (∃ s : I → ℝ, (∀ i, consent g (r i) (s i)) ∧ ∀ i j, s i - s j≤d) ↔ K≤d := by
  intro K d; have gp := rate.1
  let U := fun i => (r i) ^ 2 / g; let L := fun i => 1 - (1 - r i) ^ 2 / g
  have u i : 0≤U i := div_nonneg (sq_nonneg _) gp.le
  have l i : L i≤1 := by dsimp [L]; linarith only [div_nonneg (sq_nonneg (1 - r i)) gp.le]
  have overlap i : L i≤U i := by
    have z : g≤(r i) ^ 2 + (1 - r i) ^ 2 := by nlinarith only [rate.2, sq_nonneg (r i - 1 / 2)]
    dsimp [U, L]; apply (mul_le_mul_iff_of_pos_right gp).mp; field_simp; nlinarith only [z]
  have uMin i : U a≤U i := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (range a).1 (ends i).1 2) gp.le
  have lMax i : L i≤L b := by
    dsimp [L]; have z := div_le_div_of_nonneg_right (pow_le_pow_left₀
      (sub_nonneg.mpr (range b).2) (show 1 - r b≤1 - r i by linarith only [(ends i).2]) 2) gp.le
    linarith only [z]
  have form : K=max 0 (L b - U a) := by dsimp [K, L, U]; congr 1; ring
  have test i v : consent g (r i) v ↔ v ∈ Set.Icc 0 1 ∧ L i≤v ∧ v≤U i := by
    dsimp [consent, L, U]; rw [le_div_iff₀ gp]; constructor
    · rintro ⟨box, p, q⟩; refine ⟨box, ?_, by linarith only [p]⟩
      have t := (le_div_iff₀ gp).2 (show (1 - v) * g≤(1 - r i) ^ 2 by linarith only [q]); linarith
    · rintro ⟨box, p, q⟩; refine ⟨box, by linarith only [q], ?_⟩
      have t := (le_div_iff₀ gp).1 (show 1 - v≤(1 - r i) ^ 2 / g by linarith only [p]); linarith
  rw [form]; constructor
  · rintro ⟨s, ok, var⟩; apply max_le
    · linarith only [var a a]
    · linarith only [((test ..).1 (ok b)).2.1, ((test ..).1 (ok a)).2.2, var b a]
  · intro gte; let z := min 1 (U a); let s := fun i => max z (L i)
    have zn : 0≤z := le_min zero_le_one (u a)
    refine ⟨s, ?_, ?_⟩
    · intro i; apply (test ..).2; exact ⟨⟨zn.trans (le_max_left ..), max_le (min_le_left ..) (l i)⟩,
        le_max_right .., max_le ((min_le_right ..).trans (uMin i)) (overlap i)⟩
    · intro i j; have base : z≤s j := le_max_left ..; have nn := (le_max_left ..).trans gte
      have upper := (le_max_right ..).trans gte; dsimp [s]; apply sub_le_iff_le_add.mpr
      apply max_le (by linarith only [base, nn])
      rcases le_total 1 (U a) with hi|lo
      · dsimp [z] at base; rw [min_eq_left hi] at base; linarith only [base, l i, nn]
      · dsimp [z] at base; rw [min_eq_right lo] at base; linarith only [upper, lMax i, base]

end MathlibExt.GameTheory.JointFilingAmplitude
