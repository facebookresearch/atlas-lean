/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Funded pledges with a proportional failure bonus -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssurancePledgeBonus
open Finset

/-- **A pledger's return with other pledges fixed.** At or above the funding target $T$
a participant values the project at $v$ and pays the full pledge $y$. Below the target
all pledges are refunded and a nonnegative external bonus $B$ is divided in proportion
to the pledges. With no pledges at all the bonus payment is zero. The quantity $a$ is
the sum of the other pledges; the project and bonus are not both paid in the same state.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, considers public projects.
The unsuccessful-pledge bonus and payoffs are specified here. -/
def payoff (T v B a y : ℝ) := if T ≤ a + y then v - y else B * y / (a + y)

/-- **A failure bonus imposes an exact ceiling on funded pledges.** Assume finitely many
participants, a positive target, nonnegative project values and nonnegative real
pledges totaling at least the target.
For a nonnegative bonus the profile is a Nash equilibrium precisely when the
total equals the target and $(T+B)x_i≤Tv_i$ for every pledger. If each pledge is at
most the pledger's value and the total equals the target, there is a positive pledger
$j$ for which $T(v_j-x_j)/x_j$ is the greatest sustainable bonus. Thus the binding
constraint comes from a participant who could reduce the pledge by arbitrarily little;
an exact best deviation on the unfunded side is not required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, describes project funding.
The deviation criterion and sharp bonus at a given funded profile are derived here. -/
theorem funded {I : Type*} [Fintype I] (v x : I → ℝ) (vn : ∀ i, 0 ≤ v i) (xn : ∀ i, 0 ≤ x i)
    (T : ℝ) (tp : 0 < T) (reached : T ≤ ∑ i, x i) :
    let S := ∑ i, x i
    let stable := fun B => ∀ i,∀ y ≥ 0, payoff T (v i) B (S - x i) y ≤ v i - x i
    (∀ B ≥ 0, stable B ↔ S=T ∧ ∀ i, (T + B) * x i ≤ T * v i) ∧
      (S=T → (∀ i, x i ≤ v i) → ∃ j, 0 < x j ∧ IsGreatest {B | 0 ≤ B ∧ stable B}
        (T * (v j - x j) / x j)) := by
  classical
  intro S stable
  have bound i : x i ≤ S := single_le_sum (fun j _ => xn j) (mem_univ i)
  have live : ∃ i, 0 < x i := by
    by_contra! no; have z : S=0 := sum_eq_zero (fun i _ => le_antisymm (no i) (xn i)); linarith
  have char B (bn : 0 ≤ B) : stable B ↔ S=T ∧ ∀ i, (T + B) * x i ≤ T * v i := by
    constructor
    · intro st; have exactT : S=T := by
        by_contra ne; obtain ⟨i, xi⟩ := live; let e := min (x i) (S - T) / 2
        have big := lt_of_le_of_ne reached (Ne.symm ne)
        have pos : 0 < e := half_pos (lt_min xi (sub_pos.mpr big))
        have e1 : e ≤ x i := by dsimp [e]; linarith only [min_le_left (x i) (S - T), xi]
        have e2 : e ≤ S - T := by dsimp [e]; linarith only [min_le_right (x i) (S - T), big]
        have dev := st i (x i - e) (sub_nonneg.mpr e1)
        rw [payoff, ite_eq_left (by linarith only [e2])] at dev; linarith
      refine ⟨exactT, ?_⟩; intro i; by_cases xi : 0 < x i
      · by_contra! more
        let C := v i - x i; let g := B * x i - T * C; let a := |B - C|+1
        have gp : 0 < g := by dsimp [g, C]; linarith only [more]
        have ap : 0 < a := by dsimp [a]; positivity
        let e := min (x i / 2) (g / (2 * a))
        have pos : 0 < e := lt_min (half_pos xi) (div_pos gp (by positivity))
        have small : e < x i := (min_le_left ..).trans_lt (half_lt_self xi)
        have en : e * (2 * a) ≤ g := (le_div_iff₀ (by positivity)).1 (min_le_right ..)
        have ca : B - C ≤ a := by dsimp [a]; linarith only [le_abs_self (B - C)]
        have dev := st i (x i - e) (sub_pos.mpr small).le
        rw [payoff, ite_eq_right (by linarith only [exactT, pos])] at dev
        have den : 0 < S - x i + (x i - e) := by linarith only [bound i, small]
        have u := (div_le_iff₀ den).1 dev; change _ ≤ C * _ at u
        change B * x i - T * C > 0 at gp; dsimp [g] at en
        have side := mul_le_mul_of_nonneg_left ca pos.le
        nlinarith only [u, side, en, gp, show S * C=T * C by rw [exactT]]
      · have e := le_antisymm (le_of_not_gt xi) (xn i); rw [e, mul_zero]
        exact mul_nonneg tp.le (vn i)
    · rintro ⟨sum, lim⟩ i y yn; dsimp [payoff]; split_ifs with good
      · linarith only [sum, good]
      · have o := sub_nonneg.mpr (bound i); by_cases den : S - x i + y=0
        · rw [den, div_zero]; apply sub_nonneg.mpr
          apply le_of_mul_le_mul_left (a := T) _ tp
          linarith only [lim i, mul_nonneg bn (xn i)]
        · apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg o yn) (Ne.symm den))).2
          have less : y ≤ x i := by linarith only [good, sum]
          have first := mul_nonneg o (sub_nonneg.mpr less)
          have step : y * T ≤ x i * (S - x i + y) := by
            nlinarith only [first, show y * T=y * S by rw [sum]]
          have u : B * x i ≤ T * (v i - x i) := by linarith only [lim i]
          have w := mul_le_mul_of_nonneg_left step bn
          have z := mul_le_mul_of_nonneg_right u (add_nonneg o yn)
          apply le_of_mul_le_mul_left (a := T) _ tp; nlinarith only [w, z]
  refine ⟨char, ?_⟩; intro eq affordable
  let P := univ.filter (fun i => 0 < x i); obtain ⟨i, hi⟩ := live
  have ne : P.Nonempty := ⟨i, by simpa [P] using hi⟩
  let f := fun j => T * (v j - x j) / x j
  obtain ⟨j, hj, best⟩ := exists_min_image P f ne
  have jp : 0 < x j := (mem_filter.mp hj).2
  have fn : 0 ≤ f j := div_nonneg (mul_nonneg tp.le (sub_nonneg.mpr (affordable j))) jp.le
  refine ⟨j, jp,⟨⟨fn, (char _ fn).2 ⟨eq, ?_⟩⟩, ?_⟩⟩
  · intro k; by_cases kpos : 0 < x k
    · have h := (le_div_iff₀ kpos).1 (best k (by simpa [P] using kpos)); linarith only [h]
    · rw [le_antisymm (le_of_not_gt kpos) (xn k), mul_zero]; exact mul_nonneg tp.le (vn k)
  · rintro B ⟨bn, st⟩; apply (le_div_iff₀ jp).2; linarith only [((char B bn).1 st).2 j]

end MathlibExt.GameTheory.AssurancePledgeBonus
