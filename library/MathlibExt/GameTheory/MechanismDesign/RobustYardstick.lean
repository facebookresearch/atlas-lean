/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Robust incentive pay can exclude a positively correlated peer signal -/

@[expose] public section
namespace MathlibExt.GameTheory.RobustYardstick

/-- **Noise variance of a two-measure linear bonus.** The worker receives coefficient
$x$ on its own performance and $y$ on a peer's measurement. Both noise variances are
one; their correlation is $r$. A unit of worker effort raises the expected primary
measure by one and the peer measure by an unknown $g$ in the interval $[l,h]$. A
robust bonus must provide marginal effort incentive $x+gy≥1$ for every such $g$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, describes incentives
in joint work. The uncertain spillover and the linear risk criterion are defined here. -/
def risk (r x y : ℝ) := x ^ 2 + 2 * r * x * y + y ^ 2

/-- **Ambiguity can force silence even though either known spillover makes the peer useful.**
Assume unit signal variances, positive correlation strictly below one, and a genuine
spillover interval $l<h$. Ignoring the peer costs one unit of risk. If the interval
contains the correlation, this is the unique least-risk robust bonus. If it lies wholly
to either side, a strict risk reduction is possible and *every* risk-reducing robust
bonus has negative peer weight on the lower side and positive weight on the upper side.
When the correlation lies strictly inside, narrowing the interval near either endpoint
permits strict savings with opposite-signed bonuses, without learning the exact spillover.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns an incentive
problem between coworkers. The robust silence interval and incompatible savings are proved here. -/
theorem silence (r l h : ℝ) (corr : r ∈ Set.Ioo 0 1) (unknown : l < h) :
    let fits := fun (a b x y : ℝ) => ∀ g ∈ Set.Icc a b, 1≤x + g * y
    let saves := fun a b y => ∃ x, fits a b x y ∧ risk r x y<1
    (l≤r ∧ r≤h ↔ ∀ x y, fits l h x y →
      1≤risk r x y ∧ (risk r x y=1 ↔ x=1 ∧ y=0)) ∧
      ((∃ y<0, saves l h y) ↔ h<r) ∧ ((∃ y>0, saves l h y) ↔ r<l) ∧
      (∀ y, saves l h y → (y<0 ∧ h<r) ∨ (0<y ∧ r<l)) ∧
      (l<r ∧ r<h → (∃ y<0, saves l ((l + r) / 2) y) ∧ ∃ y>0, saves ((r + h) / 2) h y) := by
  intro fits saves
  have pos : 0<1 - r ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr corr.2)
      (show 0<1 + r by linarith only [corr.1])]
  have expand x y : risk r x y=(x + r * y) ^ 2 + (1 - r ^ 2) * y ^ 2 := by dsimp [risk]; ring
  have falls x y (low : risk r x y<1) : x + r * y<1 := by
    rw [expand] at low
    nlinarith only [low, mul_nonneg pos.le (sq_nonneg y), sq_nonneg (x + r * y - 1)]
  have signs a b (ab : a≤b) y (win : saves a b y) : (y<0 ∧ b<r) ∨ (0<y ∧ r<a) := by
    obtain ⟨x, ok, save⟩ := win; have f := falls _ _ save
    have L := ok a ⟨le_rfl, ab⟩; have H := ok b ⟨ab, le_rfl⟩
    rcases lt_trichotomy y 0 with neg|zero|positive
    · left; refine ⟨neg, ?_⟩; by_contra! no
      nlinarith only [f, H, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr no) neg.le]
    · rw [zero, mul_zero, add_zero] at f L; linarith only [f, L]
    · right; refine ⟨positive, ?_⟩; by_contra! no
      nlinarith only [f, L, mul_nonneg (sub_nonneg.mpr no) positive.le]
  have gain s (ne : s≠r) : ∃ y, (0<y ↔ r<s) ∧ (y<0 ↔ s<r) ∧ risk r (1 - s * y) y<1 := by
    let D := (s - r) ^ 2 + (1 - r ^ 2); have dp : 0<D := by dsimp [D]; positivity
    let y := (s - r) / D; have id : y * D=s - r := div_mul_cancel₀ _ dp.ne'
    have neg : y<0 ↔ s<r := by dsimp [y]; rw [div_lt_iff₀ dp, zero_mul, sub_neg]
    refine ⟨y, (div_pos_iff_of_pos_right dp).trans sub_pos, neg, ?_⟩
    have yn : y≠0 := div_ne_zero (sub_ne_zero.mpr ne) dp.ne'
    have z := mul_pos dp (sq_pos_of_ne_zero yn)
    dsimp [risk, D] at id z ⊢; nlinarith only [z, congrArg (·*y) id]
  have leftGain a b (br : b<r) : ∃ y<0, saves a b y := by
    obtain ⟨y, _, sg, v⟩ := gain _ br.ne; have neg := sg.2 br
    refine ⟨y, neg, 1 - b * y, ?_, v⟩; intro g hg
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg.2) neg.le]
  have rightGain a b (rl : r<a) : ∃ y>0, saves a b y := by
    obtain ⟨y, sg, _, v⟩ := gain _ rl.ne'; have positive := sg.2 rl
    refine ⟨y, positive, 1 - a * y, ?_, v⟩; intro g hg
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg.1) positive.le]
  refine ⟨⟨?_, ?_⟩,⟨?_, leftGain _ _⟩,⟨?_, rightGain _ _⟩, signs _ _ unknown.le, ?_⟩
  · intro inside x y ok; have bound := ok r inside
    have unit : 1≤(x + r * y) ^ 2 := by nlinarith only [sq_nonneg (x + r * y - 1), bound]
    rw [expand]; refine ⟨by nlinarith only [unit, mul_nonneg pos.le (sq_nonneg y)], ?_⟩
    constructor
    · intro eq; have ey : y=0 := by
        by_contra ne; nlinarith only [unit, eq, mul_pos pos (sq_pos_of_ne_zero ne)]
      subst y; have e : x=1 ∨ x= -1 := by simpa using eq
      have b : 1≤x := by simpa using bound
      exact ⟨by rcases e with e|e <;> linarith, rfl⟩
    · rintro ⟨rfl, rfl⟩; ring
  · intro all; by_contra! no
    have block y (hy : saves l h y) : False := by
      obtain ⟨x, ok, lt⟩ := hy; exact lt.not_ge (all _ _ ok).1
    rcases le_or_gt l r with lr|rl
    · obtain ⟨y, _, v⟩ := leftGain l h (no lr); exact block _ v
    · obtain ⟨y, _, v⟩ := rightGain l h rl; exact block _ v
  · rintro ⟨y, neg, w⟩; rcases signs _ _ unknown.le _ w with m|m
    · exact m.2
    · linarith only [neg, m.1]
  · rintro ⟨y, positive, w⟩; rcases signs _ _ unknown.le _ w with m|m
    · linarith only [positive, m.1]
    · exact m.2
  · intro mid; exact ⟨leftGain _ _ (by linarith only [mid.1]),
      rightGain _ _ (by linarith only [mid.2])⟩

end MathlibExt.GameTheory.RobustYardstick
