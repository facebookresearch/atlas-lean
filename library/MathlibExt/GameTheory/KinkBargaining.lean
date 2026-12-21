/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A kink in bargaining utility -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.KinkBargaining

/-- **Bargaining product with two marginal rates.** Split a unit resource with zero
disagreement payoffs. The first agent receives $x$ and has linear utility. The second gets
$1-x$ and values its first $s$ units at rate one and the rest at rate $b$, where $0<b≤1$
and $0≤s≤1$. The first marginal rate is one. Unlike the source, the second utility is not
rescaled to take the value one at one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.7, p. 213, discusses a linear and a
concave utility and gives a square-root example. This piecewise-linear family is defined here. -/
def product (s b x : ℝ) := x * min (1 - x) (b * (1 - x) + (1 - b) * s)

/-- **First agent's candidate share.** For a kink $s$ in $[0,1]$ and marginal rate $0<b≤1$,
use one half if the original equal division lies in the linear part of the second utility.
Otherwise take the smaller of $1-s$ and the interior vertex $(b+(1-b)s)/(2b)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.7, p. 213, treats maximization of a
Nash product on splits of one. The candidate for this kinked family is constructed here. -/
def share (s b : ℝ) := if 1 / 2 ≤ s then 1 / 2 else min (1 - s) ((b + (1 - b) * s) / (2 * b))

/-- **Unique three-regime bargaining division.** With changing marginal rate $0<b≤1$ after
$s∈[0,1]$, the first agent's candidate share is feasible and at least one half. It is the
unique maximizer on $[0,1]$: there is an equal-split regime, an optimum right at the kink,
and a stationary point on the lower-slope branch, with coincident candidates at boundaries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.7, p. 213, analyzes a risk-neutral
agent and a concave utility. Uniqueness of the Nash bargaining solution is Remark 12.4.5, p. 211.
Example 12.4.7 does not give the explicit three-case formula for this two-slope utility. -/
theorem maximizer (s b : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    share s b ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      product s b x ≤ product s b (share s b) ∧
      (product s b x = product s b (share s b) ↔ x = share s b) := by
  let f := fun x : ℝ => x * (1 - x)
  let g := fun x : ℝ => x * (b * (1 - x) + (1 - b) * s)
  let z := (b + (1 - b) * s) / (2 * b)
  have den : 0 < 2 * b := by linarith
  have vertex : 2 * b * z = b + (1 - b) * s := by dsimp [z]; field_simp
  have half : 1 / 2 ≤ z := (le_div_iff₀ den).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hs.1])
  have fg (x : ℝ) (hx : 0 ≤ x) : product s b x ≤ f x ∧ product s b x ≤ g x :=
    ⟨mul_le_mul_of_nonneg_left (min_le_left ..) hx, mul_le_mul_of_nonneg_left (min_le_right ..) hx⟩
  have fside (x : ℝ) (h : 1 - s ≤ x) : product s b x = f x := by
    unfold product; rw [min_eq_left];
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ s - (1 - x) by linarith)]
  have gside (x : ℝ) (h : x ≤ 1 - s) : product s b x = g x := by
    unfold product; rw [min_eq_right];
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ 1 - x - s by linarith)]
  have gdiff (x y : ℝ) : g y - g x = (y - x) * b * (2 * z - y - x) := by
    dsimp [g]; linear_combination (y - x) * vertex.symm
  have fdiff (x y : ℝ) : f y - f x = (y - x) * (1 - y - x) := by dsimp [f]; ring
  let a := share s b
  suffices h : a ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ a →
      product s b x < product s b a by
    refine ⟨h.1, ?_⟩; intro x hx; by_cases e : x=a
    · change _ ≤ product s b a ∧ (_ = product s b a ↔ x=a); simp [e]
    · have lt := h.2 x hx e; exact ⟨lt.le,⟨fun eq => (lt.ne eq).elim, fun eq => (e eq).elim⟩⟩
  by_cases big : 1 / 2 ≤ s
  · have eq : a=1 / 2 := by simp only [a, share, big,↓reduceIte]
    rw [eq]; refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩; intro x hx ne
    rw [fside (1 / 2) (by linarith)]; apply (fg x hx.1).1.trans_lt
    dsimp [f]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  · have small : s < 1 / 2 := lt_of_not_ge big
    by_cases low : z ≤ 1 - s
    · have eq : a=z := by
        change share s b = z; simp only [share, big,↓reduceIte]; exact min_eq_right low
      rw [eq]; refine ⟨⟨half, by linarith [hs.1]⟩, ?_⟩; intro x hx ne
      rw [gside z low]; apply (fg x hx.1).2.trans_lt
      have h := gdiff x z; nlinarith [mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · have ge : 1 - s ≤ z := le_of_not_ge low
      have eq : a=1 - s := by
        change share s b = 1 - s; simp only [share, big,↓reduceIte]; exact min_eq_left ge
      rw [eq]; refine ⟨⟨by linarith, by linarith [hs.1]⟩, ?_⟩; intro x hx ne
      rcases lt_or_gt_of_ne ne with left|right
      · rw [gside _ le_rfl]; apply (fg x hx.1).2.trans_lt
        have h := gdiff x (1 - s)
        nlinarith only [h, mul_pos (mul_pos (sub_pos.mpr left) hb)
          (show 0 < 2 * z - (1 - s) - x by linarith)]
      · rw [fside _ le_rfl]; apply (fg x hx.1).1.trans_lt
        have h := fdiff x (1 - s)
        nlinarith only [h, mul_pos_of_neg_of_neg (show 1 - s - x < 0 by linarith)
          (show 1 - (1 - s) - x < 0 by linarith)]

/-- **When the neutral agent gains strictly.** In the two-slope bargaining model with a
positive second marginal rate no larger than one, the first agent gets strictly more than
half precisely when the kink is strictly between zero and one half and the marginal rate
actually drops. In particular, when $1/2 ≤ s ≤ 1$ the share is not strictly more than one half,
even when $b<1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.4.7, p. 213, discusses a strict gain for
the linear agent. The precise strictness condition for this concave family is proved here. -/
theorem strict_iff (s b : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < b) (h1 : b ≤ 1) :
    1 / 2 < share s b ↔ 0 < s ∧ s < 1 / 2 ∧ b < 1 := by
  have den : 0 < 2 * b := by linarith
  unfold share; split_ifs with big
  · constructor
    · intro h; linarith
    · rintro ⟨_, h, _⟩; linarith
  · rw [lt_min_iff, lt_div_iff₀ den]; constructor
    · rintro ⟨_, h⟩; have z : 0 < (1 - b) * s := by linarith
      have pos : 0 < 1 - b := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hs.1]
      have hp : 0 < s := by
        by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hh]
      exact ⟨hp, lt_of_not_ge big, by linarith⟩
    · rintro ⟨pos, small, drop⟩; exact ⟨by linarith, by nlinarith [mul_pos (sub_pos.mpr drop) pos]⟩

end MathlibExt.GameTheory.KinkBargaining
