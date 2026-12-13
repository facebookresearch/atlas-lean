/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Joint replenishment with integer visit ratios -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PiggybackOrderCycle

/-- **Long-run cost of a nested two-buyer ordering schedule.** One buyer replenishes
at every base interval of length $t>0$ and the other joins every $k$th visit. Pay
shared dispatch $D$ at every departure and own setup charges $a,b$ on visits by
the respective buyers. Per-date holding charges are $ht$ and $gkt$. An order on
a joint date needs only one dispatch. All figures are in the same cost units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The ordering and holding costs are specified here. -/
def cost (D a b h g : ℝ) (k : ℕ) (t : ℝ) := (D + a + b / (k : ℝ)) / t + (h + k * g) * t

/-- **At most one buyer can save money by skipping dispatches.** For strictly positive
setup, dispatch and holding charges, each positive integer visit ratio has a unique
best base interval. With $x=(D+a)g$ and $y=bh$, the best ratios are exactly the
integers $k≥1$ with $k(k-1)x≤y≤k(k+1)x$, including both optimizers at a boundary.
The two possible roles share the synchronized benchmark. Skipping can strictly
improve it in the displayed order precisely when $y>2x$; the reversed roles
cannot also admit a strict improvement. Thus the dispatch charge can rule out
all profitable skipping even with unequal own setup and holding charges.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
alternative-choice comparison. The joint schedule criteria are derived here. -/
theorem cycles (D a b h g : ℝ) (dp : 0 < D) (ap : 0 < a) (bp : 0 < b)
    (hp : 0 < h) (gp : 0 < g) :
    let P := fun (a b h g : ℝ) (k : ℕ) => (D + a + b / (k : ℝ)) * (h + k * g)
    let T := fun k : ℕ => Real.sqrt ((D + a + b / (k : ℝ)) / (h + k * g))
    let x := (D + a) * g; let y := b * h
    (∀ k : ℕ, 0<k → 0<T k ∧ (cost D a b h g k (T k)) ^ 2=4 * P a b h g k ∧
      ∀ t : ℝ, 0<t → cost D a b h g k (T k)≤cost D a b h g k t ∧
        (cost D a b h g k t=cost D a b h g k (T k) ↔ t=T k)) ∧
      (∀ k : ℕ, 0<k → ((∀ j : ℕ, 0 < j → P a b h g k≤P a b h g j) ↔
        ((k : ℝ) - 1) * k * x≤y ∧ y≤k * ((k : ℝ) + 1) * x)) ∧
      ((∃ k : ℕ, 0<k ∧ P a b h g k<P a b h g 1) ↔ 2 * x<y) ∧
        (2 * x<y → ∀ j : ℕ, 0 < j → P b a g h 1≤P b a g h j) := by
  intro P T x y
  have opt (A B H G : ℝ) (pA : 0<A) (pB : 0<B) (pH : 0<H) (pG : 0<G) k (nk : 0<k) :
      (∀ j : ℕ, 0 < j → P A B H G k≤P A B H G j) ↔
      ((k : ℝ) - 1) * k * ((D + A) * G)≤B * H ∧ B * H≤k * ((k : ℝ) + 1) * ((D + A) * G) := by
    let u := (D + A) * G; let v := B * H; have up : 0<u := by dsimp [u]; positivity
    have kp : (0 : ℝ)<k := by exact_mod_cast nk
    have test j (nj : 0 < j) : P A B H G k≤P A B H G j ↔ 0≤((j : ℝ) - k) * (j * k * u - v) := by
      have jp : (0 : ℝ)<j := by exact_mod_cast nj
      have id : (P A B H G j - P A B H G k) * (j * k : ℝ)=((j : ℝ) - k) * (j * k * u - v) := by
        dsimp [P, u, v]; field_simp; ring
      rw [← id]; exact sub_nonneg.symm.trans (mul_nonneg_iff_of_pos_right (mul_pos jp kp)).symm
    change _ ↔ ((k : ℝ) - 1) * k * u≤v ∧ v≤k * ((k : ℝ) + 1) * u
    constructor
    · intro best; have hi := (test (k + 1) (by omega)).1 (best _ (by omega)); push_cast at hi
      constructor
      · by_cases e : k=1
        · rw [e]; norm_num; exact mul_nonneg pB.le pH.le
        · have nj : 0<k - 1 := by omega
          have lo := (test (k - 1) nj).1 (best _ nj)
          rw [Nat.cast_sub (by omega : 1≤k)] at lo; norm_num at lo; nlinarith only [lo]
      · nlinarith only [hi]
    · rintro ⟨lo, hi⟩ j nj; apply (test j nj).2; rcases lt_trichotomy j k with less|tie|more
      · have gap : (j : ℝ) + 1≤k := by exact_mod_cast Nat.succ_le_of_lt less
        have scale := mul_le_mul_of_nonneg_right (show (j : ℝ)≤k - 1 by linarith)
          (mul_nonneg kp.le up.le)
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith only [lo, scale])
      · subst j; simp
      · have gap : (k : ℝ) + 1≤j := by exact_mod_cast Nat.succ_le_of_lt more
        have scale := mul_le_mul_of_nonneg_right gap (mul_nonneg kp.le up.le)
        apply mul_nonneg (by linarith) (by nlinarith only [hi, scale])
  refine ⟨?_, opt a b h g ap bp hp gp, ?_, ?_⟩
  · intro k nk; have kp : (0 : ℝ)<k := by exact_mod_cast nk
    let A := D + a + b / (k : ℝ); let H := h + k * g
    have pA : 0<A := by dsimp [A]; positivity
    have pH : 0<H := by dsimp [H]; positivity
    have pos : 0<T k := Real.sqrt_pos.2 (div_pos pA pH)
    have e : (T k) ^ 2 * H=A := (eq_div_iff pH.ne').1 (Real.sq_sqrt (div_pos pA pH).le)
    have form : cost D a b h g k (T k)=2 * H * T k := by
      change A / T k + H * T k=_; apply mul_right_cancel₀ pos.ne'
      rw [add_mul, div_mul_cancel₀ _ pos.ne']
      nlinarith only [e]
    refine ⟨pos, ?_, ?_⟩
    · rw [form]; change _=4 * (A * H); nlinarith only [congrArg (fun z => 4 * z * H) e]
    · intro t pt
      have gap : (cost D a b h g k t - cost D a b h g k (T k)) * t=H * (t - T k) ^ 2 := by
        rw [form]; change (A / t + H * t - 2 * H * T k) * t=_
        rw [sub_mul, add_mul, div_mul_cancel₀ _ pt.ne']
        nlinarith only [e]
      have safe := mul_nonneg pH.le (sq_nonneg (t - T k))
      refine ⟨?_, ?_, ?_⟩
      · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right pt).1 (gap ▸ safe))
      · intro z; by_contra ne; rw [z, sub_self, zero_mul] at gap
        nlinarith only [gap, mul_pos pH (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · rintro rfl; rfl
  · have o := opt a b h g ap bp hp gp 1 (by decide); norm_num at o
    have vp : 0≤b * h := by positivity
    constructor
    · rintro ⟨k, nk, better⟩; by_contra! no; exact better.not_ge (o.2 ⟨vp, no⟩ k nk)
    · intro better; by_contra! no; have hi := (o.1 no).2; dsimp [x, y] at better; linarith
  · intro better; apply (opt b a g h bp ap gp hp 1 (by decide)).2
    dsimp [x, y] at better; norm_num; constructor
    · positivity
    · nlinarith only [better, mul_pos dp hp, mul_pos dp gp, mul_pos ap gp, mul_pos bp hp]

end MathlibExt.GameTheory.PiggybackOrderCycle
