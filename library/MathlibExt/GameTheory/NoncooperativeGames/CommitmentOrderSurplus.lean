/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Who commits first in a complementary investment project? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommitmentOrderSurplus

/-- **Partnership payoffs from two complementary preparations.** At controls $x,y$
in the unit interval, independent completion probabilities are $x²$ and $y$.
Both are needed for the unit receipt. The first partner gets share $s$ and pays
$x⁴/2$; the second gets the rest and pays $y³/3$. These are respectively quadratic
and cubic costs in the partners' completion probabilities. There are no transfers
on a change in leadership. The second mover observes the first mover's commitment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The observed investment order and the two cost schedules are specified here. -/
def pay (s x y : ℝ) : ℝ × ℝ := (s * x ^ 2 * y - x ^ 4 / 2, (1 - s) * x ^ 2 * y - y ^ 3 / 3)

/-- **Both partners prefer to follow, yet the more productive order need not be efficient.**
Let $0<s<1$. Against every first move the follower has a unique optimum. The first
partner optimally commits to $3s\sqrt{1-s}/2$ when leading; the second optimally
commits to $2s(1-s)$ when leading. Having the second partner lead gives a strictly
higher success probability for every share. Each partner strictly prefers the
order in which they follow. The second-led order has larger combined net payoff
exactly when $s>88/199$; at equality the two surplus levels coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, specifies optimality
against alternatives. The two commitment orders and surplus threshold are derived here. -/
theorem timing (s : ℝ) (share : s ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let r := Real.sqrt (1 - s)
    let second := fun x : ℝ => r * x; let first := fun y : ℝ => Real.sqrt (s * y)
    let X := 3 * s * r / 2; let Y := 2 * s * (1 - s)
    let A := pay s X (second X); let B := pay s (first Y) Y
    (∀ x ∈ I, second x ∈ I ∧ ∀ y ∈ I, (pay s x y).2≤(pay s x (second x)).2 ∧
      ((pay s x y).2=(pay s x (second x)).2 ↔ y=second x)) ∧
      (∀ y ∈ I, first y ∈ I ∧ ∀ x ∈ I, (pay s x y).1≤(pay s (first y) y).1 ∧
        ((pay s x y).1=(pay s (first y) y).1 ↔ x=first y)) ∧
      X ∈ I ∧ Y ∈ I ∧ (∀ x ∈ I, (pay s x (second x)).1≤A.1 ∧ ((pay s x (second x)).1=A.1 ↔ x=X)) ∧
      (∀ y ∈ I, (pay s (first y) y).2≤B.2 ∧ ((pay s (first y) y).2=B.2 ↔ y=Y)) ∧
      X ^ 2 * second X<(first Y) ^ 2 * Y ∧ A.1<B.1 ∧ B.2<A.2 ∧
      (A.1 + A.2<B.1 + B.2 ↔ 88 / 199<s) ∧ (A.1 + A.2=B.1 + B.2 ↔ s=88 / 199) := by
  intro I r second first X Y A B; have sp := share.1; have sn := sub_pos.mpr share.2
  have rr : r ^ 2=1 - s := Real.sq_sqrt sn.le; have rp : 0<r := Real.sqrt_pos.2 sn
  have ru : r≤1 := by
    by_contra! no; nlinarith only [rr, sp, mul_pos (sub_pos.mpr no) (show 0<r + 1 by linarith)]
  have sr : s * r≤1 / 2 := by nlinarith only [rr, sq_nonneg (s - r), mul_nonneg sp.le sn.le]
  have xp : 0<X := by dsimp [X]; positivity
  have yp : 0<Y := by dsimp [Y]; positivity [sn]
  have ix : X ∈ I := ⟨xp.le, by dsimp [X]; linarith only [sr]⟩
  have iy : Y ∈ I := ⟨yp.le, by dsimp [Y]; nlinarith only [sq_nonneg (s - 1 / 2)]⟩
  have sq y (hy : y ∈ I) : (first y) ^ 2=s * y := Real.sq_sqrt (mul_nonneg sp.le hy.1)
  have finish (u v a b c : ℝ) (nn : 0≤c) (nz : a≠b → 0<c) (gap : v - u=(a - b) ^ 2 * c) :
      u≤v ∧ (u=v ↔ a=b) := by
    refine ⟨by nlinarith only [gap, mul_nonneg (sq_nonneg (a - b)) nn], ?_, ?_⟩
    · intro tie; by_contra ne
      nlinarith only [tie, gap, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (nz ne)]
    · rintro rfl; nlinarith only [gap]
  have profits y (hy : y ∈ I) : (pay s (first y) y).1=s ^ 2 * y ^ 2 / 2 ∧
      (pay s (first y) y).2=(1 - s) * s * y ^ 2 - y ^ 3 / 3 := by
    dsimp [pay]; rw [show (first y) ^ 4=((first y) ^ 2) ^ 2 by ring, sq _ hy]; constructor <;> ring
  let M := s ^ 3 * (1 - s) ^ 2
  have mp : 0<M := mul_pos (pow_pos sp 3) (sq_pos_of_pos sn)
  have xx : X ^ 2=9 / 4 * s ^ 2 * (1 - s) := by dsimp [X]; nlinarith only [congrArg (s ^ 2*·) rr]
  have sx : second X=3 * s * (1 - s) / 2 := by
    dsimp [second, X]; nlinarith only [congrArg (s*·) rr]
  have vals : A.1=27 / 32 * M * s ∧ A.2=9 / 4 * M * (1 - s) ∧
      B.1=2 * M * s ∧ B.2=4 / 3 * M * (1 - s) := by
    dsimp only [A, B]; rw [(profits _ iy).1, (profits _ iy).2]; dsimp [pay]
    rw [show X ^ 4=(X ^ 2) ^ 2 by ring, xx, sx]; dsimp [Y, M]
    exact ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨?_, ?_, ix, iy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; have z : 0≤second x := mul_nonneg rp.le hx.1
    refine ⟨⟨z, (mul_le_mul_of_nonneg_left hx.2 rp.le).trans (by simpa using ru)⟩, ?_⟩
    intro y hy; apply finish (c := (y + 2 * second x) / 3)
    · linarith [hy.1]
    · intro ne; by_contra! no; exact ne (by linarith [hy.1])
    · dsimp [pay, second]; nlinarith only [congrArg (fun v => v * x ^ 2 * (r * x - y)) rr]
  · intro y hy; have fp : 0≤first y := Real.sqrt_nonneg _
    have bound : first y≤1 := by
      by_contra! no; nlinarith only [sq y hy, mul_nonneg sp.le (sub_nonneg.mpr hy.2), share.2,
        mul_pos (sub_pos.mpr no) (show 0<first y + 1 by linarith)]
    refine ⟨⟨fp, bound⟩, ?_⟩; intro x hx; apply finish (c := (x + first y) ^ 2 / 2)
    · positivity
    · intro ne; have pos : 0<x + first y := by by_contra! no; exact ne (by linarith [hx.1])
      positivity
    · dsimp [pay]; nlinarith only [congrArg (fun t => (x ^ 2 - (first y) ^ 2) * t) (sq y hy)]
  · intro x hx; apply finish (c := (3 * x ^ 2 + 2 * x * X + X ^ 2) / 6)
    · positivity [hx.1]
    · intro _; positivity [hx.1]
    · dsimp [A, pay, second, X]; ring
  · intro y hy; apply finish (c := (2 * y + Y) / 6)
    · linarith [hy.1]
    · intro _; linarith [hy.1]
    · dsimp only [B]; rw [(profits _ iy).2, (profits _ hy).2]; dsimp [Y]; ring
  · rw [xx, sx, sq _ iy]; dsimp [Y, M] at *; nlinarith only [mp]
  · rw [vals.1, vals.2.2.1]; nlinarith only [mul_pos mp sp]
  · rw [vals.2.1, vals.2.2.2]; nlinarith only [mul_pos mp sn]
  · rw [vals.1, vals.2.1, vals.2.2.1, vals.2.2.2]
    constructor
    · intro better; by_contra! no; nlinarith only [better, mul_nonneg mp.le (sub_nonneg.mpr no)]
    · intro higher; nlinarith only [mul_pos mp (sub_pos.mpr higher)]
  · rw [vals.1, vals.2.1, vals.2.2.1, vals.2.2.2]
    constructor
    · intro eq; apply mul_left_cancel₀ mp.ne'; nlinarith only [eq]
    · intro eq; rw [eq]; ring

end MathlibExt.GameTheory.CommitmentOrderSurplus
