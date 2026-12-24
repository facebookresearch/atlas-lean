/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Terminal sensitivity in alternating offers -/

@[expose] public section
namespace MathlibExt.GameTheory.AlternatingOfferMemory

/-- **Immediate-acceptance proposer share.** For a unit pie let $z$ be the next proposer's
share if today's offer is rejected. If delay multiplies the pie by $d$, a responder willing
to accept at indifference needs $dz$ today. Paying exactly that amount leaves $1-dz$ to
the current proposer. Iterate over a chronological list of dated discounts, ending at a given
terminal share. The result concerns the backward share calculation, not off-path play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, asks about stationary offers
under constant shrinkage. This finite schedule recursion is defined here. -/
noncomputable def share : List ℝ → ℝ → ℝ
  | [], z => z
  | d::ds, z => 1 - d * share ds z

/-- **Exact coefficient of the terminal promise.** For a finite schedule of discounts in
$[0,1]$, all continuation shares stay in $[0,1]$ whenever the terminal share does. Changing
the terminal promise by $y-x$ changes the first proposer's share by that amount times the
product of the discounts with sign $(-1)^n$, where $n$ is the number of offers. Hence the
absolute sensitivity is exactly the discount product; a single zero discount erases it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, uses alternating proposals
and a shrinking pie. The finite-schedule sensitivity identity is derived here. -/
theorem sensitivity (ds : List ℝ) (valid : ∀ d ∈ ds, d ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    (x ∈ Set.Icc (0 : ℝ) 1 → share ds x ∈ Set.Icc (0 : ℝ) 1) ∧
      share ds y - share ds x = (-1 : ℝ) ^ ds.length * ds.prod * (y - x) ∧
      |share ds y - share ds x| = ds.prod*|y - x| := by
  induction ds with
  | nil => simp [share]
  | cons d ds ih =>
    have hd := valid d (by simp)
    obtain ⟨inner, diff, adiff⟩ := ih (fun a ha => valid a (by simp [ha]))
    constructor
    · intro hx; have hg := inner hx; constructor <;> dsimp [share]
      · nlinarith [mul_le_mul_of_nonneg_left hg.2 hd.1, hd.2]
      · linarith [mul_nonneg hd.1 hg.1]
    · have eq : share (d::ds) y - share (d::ds) x = -d * (share ds y - share ds x) := by
        simp [share]; ring
      refine ⟨?_, ?_⟩
      · rw [eq, diff, List.prod_cons, List.length_cons, pow_succ]; ring
      · rw [eq, abs_mul, abs_neg, abs_of_nonneg hd.1, adiff, List.prod_cons]; ring

/-- **Alternating discount pair and exact finite-horizon error.** Let $a,b∈[0,1]$ with
$ab<1$ be the shrink factors on alternating rejections. On the first proposer's turns the
unique repeating share is $p=(1-a)/(1-ab)$. After $k$
complete pairs followed by terminal share $z$, the first share is exactly $p+(ab)^k(z-p)$.
This formula includes a zero rate and a horizon of zero pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.2, p. 215, asks about the
constant-discount model. The fixed point $p=(1-a)/(1-ab)$ is the first proposer's
perfect-equilibrium share in A. Rubinstein, *Perfect equilibrium in a bargaining model*,
Econometrica 50 (1982), Conclusion 2, p. 108, with $a=\delta_2$ and $b=\delta_1$; its proof
(p. 109) obtains it as the solution of $x=1-\delta_2+\delta_1\delta_2x$. -/
theorem two_rounds (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (contract : a * b < 1) (k : ℕ) (z : ℝ) : let p := (1 - a) / (1 - a * b)
    p ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ x, share [a, b] x=x ↔ x=p) ∧
      share (List.replicate k [a, b]).flatten z = p + (a * b) ^ k * (z - p) := by
  intro p; have den : 0 < 1 - a * b := sub_pos.mpr contract
  have id : p * (1 - a * b) = 1 - a := div_mul_cancel₀ _ den.ne'
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ha.2) den.le, (div_le_one den).2 (by
      nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2)])⟩, ?_, ?_⟩
  · intro x; dsimp [share]; constructor
    · intro eq; apply (eq_div_iff den.ne').2; linarith
    · rintro rfl; linarith
  · induction k with
    | zero => simp [share]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      change 1 - a * (1 - b * share (List.replicate k [a, b]).flatten z) = _
      rw [ih, pow_succ]; linear_combination -id

end MathlibExt.GameTheory.AlternatingOfferMemory
