/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Two coupon denominations and the timing of redemption -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CouponDenominationTiming

/-- **Extra redemption gained by spending the larger coupon on this purchase.**
Two coupons with faces $s$ and $1-s$, where $0≤s≤1/2$, each cover one purchase.
A purchase of size $x$ pays back no more than its price; unused face expires.
Neither coupon can be split or combined with its partner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
random choices. The coupon and spending model is specified here. -/
def lift (s x : ℝ) := min x (1 - s) - min x s

/-- **Two redemption scores for a coupon split, maximized at $1/3$ and $1-\sqrt{2}/2$.**
For $0\le s\le1/2$ write $\mathrm{avg}(a)=a-a^2/2$,
$\mathrm{seq}(s)=\mathrm{avg}(s)+\mathrm{avg}(1-s)+(1/2-s)^2/2+s(1/2-s)$ and
$\mathrm{full}(s)=s-s^2+s^3/3+(1-s)-(1-s)^3/3$, and let $o=1-\sqrt{2}/2$. If $s<1/2$, then for
every real $x$ one has $\mathrm{avg}(1-s)-\mathrm{avg}(s)\le\mathrm{lift}(s,x)$ exactly when
$x\ge1/2$. For $x\le y$, $\min(x,1-s)+\min(y,s)\le\min(x,s)+\min(y,1-s)$. Moreover $o$ lies in
$[0,1/2]$ and $o<1/3$; on $[0,1/2]$ the function $\mathrm{seq}$ has its unique maximum at $1/3$
and $\mathrm{full}$ its unique maximum at $o$; and $\mathrm{seq}(1/3)<\mathrm{full}(o)$.

Read probabilistically, take two independent purchase sizes uniform on the unit interval and
two coupons of faces $s$ and $1-s$, one per purchase. Then $\mathrm{avg}(a)$ is the mean
redemption of a coupon of face $a$ on one purchase; $\mathrm{seq}(s)$ is the mean total
redemption when today's coupon is chosen by the threshold rule above before tomorrow's purchase
is known; and $\mathrm{full}(s)$ is the mean total redemption when both purchases are known and
the larger coupon goes to the larger purchase. In that reading, advance information strictly
increases the best mean redemption. The theorem proves the statements above about these
explicit functions, not this probabilistic model.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
randomization convention. The redemption choices and optimal splits are derived here. -/
theorem design :
    let I := Set.Icc (0 : ℝ) (1 / 2)
    let avg := fun a : ℝ => a - a ^ 2 / 2
    let seq := fun s : ℝ => avg s + avg (1 - s) + (1 / 2 - s) ^ 2 / 2 + s * (1 / 2 - s)
    let full := fun s : ℝ => s - s ^ 2 + s ^ 3 / 3 + (1 - s) - (1 - s) ^ 3 / 3
    let o := 1 - Real.sqrt 2 / 2
    (∀ s ∈ I, s<1 / 2 → ∀ x : ℝ, (avg (1 - s) - avg s≤lift s x ↔ 1 / 2≤x)) ∧
      (∀ s ∈ I,∀ x y : ℝ, x≤y → min x (1 - s) + min y s≤min x s + min y (1 - s)) ∧
      o ∈ I ∧ o<1 / 3 ∧ (∀ s ∈ I, seq s≤seq (1 / 3) ∧ (seq s=seq (1 / 3) ↔ s=1 / 3)) ∧
        (∀ s ∈ I, full s≤full o ∧ (full s=full o ↔ s=o)) ∧ seq (1 / 3)<full o := by
  intro I avg seq full o
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have nn := Real.sqrt_nonneg (2 : ℝ)
  have irr : o ∈ I := by dsimp [o]; constructor <;> nlinarith
  have below : o<1 / 3 := by dsimp [o]; nlinarith only [root, nn, sq_nonneg (Real.sqrt 2 - 4 / 3)]
  have stat : 2 * o ^ 2 - 4 * o + 1=0 := by dsimp [o]; nlinarith only [root]
  have opt s (hs : s ∈ I) : full s≤full o ∧ (full s=full o ↔ s=o) := by
    have diff : full o - full s=(s - o) ^ 2 * (2 - (4 * o + 2 * s) / 3) := by
      dsimp [full]; nlinarith only [congrArg ((o - s)*·) stat]
    have pos : 0<2 - (4 * o + 2 * s) / 3 := by linarith [hs.2, irr.2]
    refine ⟨by linarith only [diff, mul_nonneg (sq_nonneg (s - o)) pos.le], ?_, ?_⟩
    · intro h; by_contra ne
      nlinarith only [diff, h, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
    · rintro rfl; rfl
  refine ⟨?_, ?_, irr, below, ?_, opt, ?_⟩
  · intro s hs lt x; dsimp [avg, lift]; by_cases lo : x≤s
    · rw [min_eq_left lo, min_eq_left (by linarith : x≤1 - s)]; constructor <;> intro h <;> linarith
    · rw [min_eq_right (le_of_not_ge lo)]; rcases le_total x (1 - s) with h | h
      · rw [min_eq_left h]; constructor <;> intro e <;> linarith
      · rw [min_eq_right h]; constructor <;> intro e <;> linarith
  · intro s hs x y xy; have a := hs.2
    simp only [min_def]; split_ifs <;> linarith
  · intro s _
    have e : seq (1 / 3) - seq s=3 / 2 * (s - 1 / 3) ^ 2 := by dsimp [seq, avg]; ring
    exact ⟨by nlinarith only [e, sq_nonneg (s - 1 / 3)],⟨fun h => by
      by_contra ne
      nlinarith only [e, h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)],
      fun h => by rw [h]⟩⟩
  · have feasible : (1 / 3 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le (by norm_num [full, seq, avg] : seq (1 / 3)<full (1 / 3))
      (opt _ feasible).1

end MathlibExt.GameTheory.CouponDenominationTiming
