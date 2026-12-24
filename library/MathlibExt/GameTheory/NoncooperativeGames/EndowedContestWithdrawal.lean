/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Compulsory opening stakes and voluntary withdrawals -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EndowedContestWithdrawal

/-- **Net receipts in a proportional-prize contest with an opening stake.** The prize
is one unit. A contestant already has $l$ tickets and may buy more at unit cost.
Holding $x≥l$ in total against $y>0$ rival tickets, the contestant receives the
fraction $x/(x+y)$ of the prize in expectation and pays only for the new tickets.
Opening stakes are positive; no contestant can sell tickets back.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. Opening stakes and the ticket rule are defined here. -/
def cash (l x y : ℝ) := x / (x + y) - (x - l)

/-- **Increasing an already large stake makes the rival withdraw voluntary spending.**
Let the larger opening stake be $a≥1/4$ and the other be $0<b≤a$. The unique
quantity equilibrium has the first contestant buy no tickets; the second ends
with $\max(b,\sqrt a-a)$. At any larger opening $A>a$ for the first contestant,
the second's total is strictly smaller if the second had been buying additional
tickets, and otherwise is unchanged. The threshold is inclusive: the second
makes no further purchase exactly when $(a+b)²≥a$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
equilibrium test. The crowding out and quitting threshold are derived here. -/
theorem withdrawal (a b : ℝ) (large : 1 / 4 ≤ a) (bp : 0 < b) (order : b ≤ a) :
    let Y := fun A : ℝ => max b (Real.sqrt A - A)
    let stable := fun x y : ℝ => a≤x ∧ b≤y ∧ (∀ z≥a, cash a z y≤cash a x y) ∧
      ∀ z≥b, cash b z x≤cash b y x
    (∀ x y, stable x y ↔ x=a ∧ y=Y a) ∧ (Y a=b ↔ a≤(a + b) ^ 2) ∧
      ∀ A>a, (Y A<Y a ↔ b<Y a) ∧ (Y A=Y a ↔ Y a=b) := by
  intro Y stable; have ap : 0<a := by linarith
  have response l y (lp : 0<l) (yp : 0<y) :
      let R := max l (Real.sqrt y - y)
      ∀ x≥l, cash l x y≤cash l R y ∧ (cash l x y=cash l R y ↔ x=R) := by
    intro R x xl; have rl : l≤R := le_max_left ..; have xp := lp.trans_le xl
    have rp := lp.trans_le rl; have t := Real.sq_sqrt yp.le; have root := Real.sqrt_pos.2 yp
    have gap : (cash l R y - cash l x y) * ((R + y) * (x + y))=
        (x - R) * ((R + y) * (x + y) - y) := by
      dsimp [cash]; field_simp [ne_of_gt (add_pos rp yp), ne_of_gt (add_pos xp yp)]; ring
    have pos : 0<(R + y) * (x + y) := mul_pos (add_pos rp yp) (add_pos xp yp)
    by_cases tie : x=R
    · subst x; simp
    · suffices lt : cash l x y<cash l R y from ⟨lt.le, iff_of_false lt.ne tie⟩
      apply sub_pos.mp; apply pos_of_mul_pos_left (b := (R + y) * (x + y)) _ pos.le; rw [gap]
      rcases le_total (Real.sqrt y - y) l with h | h
      · have eq : R=l := max_eq_left h; have lt : R<x := lt_of_le_of_ne (eq ▸ xl) (Ne.symm tie)
        have low : Real.sqrt y≤R + y := by linarith
        have lower := mul_le_mul_of_nonneg_right low root.le
        have upper := mul_lt_mul_of_pos_left (show Real.sqrt y<x + y by linarith) (add_pos rp yp)
        exact mul_pos (sub_pos.mpr lt) (by nlinarith only [t, lower, upper])
      · have eq : R=Real.sqrt y - y := max_eq_right h
        have id : (x - R) * ((R + y) * (x + y) - y)=(x - R) ^ 2 * Real.sqrt y := by
          rw [eq]
          nlinarith only [congrArg (x*·) t, congrArg (y*·) t, congrArg (Real.sqrt y*·) t, t]
        rw [id]; exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr tie)) root
  have shut y (yp : 0<y) : Real.sqrt y - y≤a := by
    have t := Real.sq_sqrt yp.le
    nlinarith only [t, large, sq_nonneg (Real.sqrt y - 1 / 2)]
  have Aresp y (yp : 0<y) (x : ℝ) (xl : a≤x) := response a y ap yp x xl
  have root := Real.sq_sqrt ap.le; have rp := Real.sqrt_pos.2 ap
  refine ⟨?_, ?_, ?_⟩
  · intro x y; constructor
    · rintro ⟨ax, by0, one, two⟩; have yp := bp.trans_le by0
      have l := Aresp y yp x ax; rw [max_eq_left (shut y yp)] at l
      have xeq := l.2.1 (le_antisymm l.1 (one a le_rfl)); subst x
      have other := response b a bp ap y by0
      exact ⟨rfl, other.2.1 (le_antisymm other.1 (two _ (le_max_left ..)))⟩
    · rintro ⟨eq1, eq2⟩; rw [eq1, eq2]; have yb : b≤Y a := le_max_left ..
      refine ⟨le_rfl, yb, ?_, fun z hz => (response b a bp ap z hz).1⟩
      intro z hz; have h := (Aresp (Y a) (bp.trans_le yb) z hz).1
      rwa [max_eq_left (shut (Y a) (bp.trans_le yb))] at h
  · change max b (Real.sqrt a - a)=b ↔ _; rw [max_eq_left_iff]
    constructor
    · intro lt; nlinarith only [root, mul_nonneg (show 0≤a + b - Real.sqrt a by linarith)
        (show 0≤a + b + Real.sqrt a by linarith)]
    · intro sq; by_contra! no
      nlinarith only [sq, root, mul_pos (show 0<Real.sqrt a - (a + b) by linarith)
        (show 0<Real.sqrt a + (a + b) by linarith)]
  · intro A gt; have Ap := ap.trans gt; have rt := Real.sq_sqrt Ap.le
    have big := Real.sqrt_lt_sqrt ap.le gt
    have half : 1 / 2≤Real.sqrt a := by
      by_contra! no
      nlinarith only [root, large, mul_pos (sub_pos.mpr no)
        (show 0<1 / 2 + Real.sqrt a by linarith)]
    have drop : Real.sqrt A - A<Real.sqrt a - a := by
      nlinarith only [root, rt, mul_pos (sub_pos.mpr big)
        (show 0<Real.sqrt A + Real.sqrt a - 1 by linarith)]
    have ya : b≤Y a := le_max_left ..; have yA : b≤Y A := le_max_left ..
    by_cases high : b<Real.sqrt a - a
    · have eq : Y a=Real.sqrt a - a := max_eq_right high.le
      have strict : Y A<Y a := by rw [eq]; exact max_lt high drop
      exact ⟨iff_of_true strict (eq ▸ high), iff_of_false strict.ne (by linarith only [eq, high])⟩
    · have eq : Y a=b := max_eq_left (le_of_not_gt high)
      have eq' : Y A=b := max_eq_left (by linarith only [high, drop]); rw [eq, eq']; simp

end MathlibExt.GameTheory.EndowedContestWithdrawal
