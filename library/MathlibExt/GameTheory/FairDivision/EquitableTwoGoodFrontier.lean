/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Equitable division of two divisible goods -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EquitableTwoGoodFrontier

/-- **Normalized utilities from two divided goods.** Both goods have unit supply. The
first person values them at $a,1-a$ and the second at $b,1-b$. If the first receives
fractions $x,y$, the second receives the remaining fractions. Thus comparing utilities
compares fractions of each person's own value for the whole endowment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, measures each
recipient's share by their own valuation. These two-good utilities are defined here. -/
def utilities (a b x y : ℝ) := (a * x + (1 - a) * y, b * (1 - x) + (1 - b) * (1 - y))

/-- **A unique max-min division with at most one shared good.** Assume $0<b<a<1$.
If $a+b≥1$, give the first person $1/(a+b)$ of good one and none of good two. Otherwise
give them all of good one and $(1-a-b)/(2-a-b)$ of good two. The two utilities agree
and exceed one half, so each prefers its own allocation. This is the unique division
maximizing the smaller normalized utility, and no other allocation weakly improves both.
Exactly at $a+b=1$ neither good is shared. At larger sums only good one is shared; at
smaller sums only good two is shared. Goods may be divided continuously without loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, concerns individual
value guarantees. The efficient equitable split and strict uniqueness are proved here. -/
theorem divide (a b : ℝ) (positive : 0 < b) (pref : b < a) (small : a < 1) :
    let I := Set.Icc (0 : ℝ) 1
    let X := if 1 ≤ a + b then 1 / (a + b) else 1
    let Y := if 1 ≤ a + b then 0 else (1 - a - b) / (2 - a - b)
    let V := if 1 ≤ a + b then a / (a + b) else (1 - b) / (2 - a - b)
    X ∈ I ∧ Y ∈ I ∧ 1 / 2 < V ∧ utilities a b X Y=(V, V) ∧ (X=1 ∧ Y=0 ↔ a + b=1) ∧
      ∀ x ∈ I,∀ y ∈ I, let u := utilities a b x y
        min u.1 u.2 ≤ V ∧ (V ≤ min u.1 u.2 ↔ x=X ∧ y=Y) := by
  intro I X Y V
  have pa := positive.trans pref; have sb := pref.trans small
  have den := add_pos pa positive; have den2 : 0 < 2 - a - b := by linarith
  have calc1 x y : b * (utilities a b x y).1 + a * (utilities a b x y).2=a - (a - b) * y := by
    dsimp [utilities]; ring
  have calc2 x y : (1 - b) * (utilities a b x y).1 + (1 - a) * (utilities a b x y).2=
      1 - b - (a - b) * (1 - x) := by dsimp [utilities]; ring
  by_cases large : 1 ≤ a + b
  · simp only [X, Y, V, ite_eq_left large]
    let z := a / (a + b); let t := 1 / (a + b)
    have v : z * (a + b)=a := div_mul_cancel₀ _ den.ne'
    have t1 : t * (a + b)=1 := div_mul_cancel₀ _ den.ne'
    have val : utilities a b t 0=(z, z) := by
      apply Prod.ext <;> dsimp [utilities, z, t] <;> field_simp [den.ne'] <;> ring
    refine ⟨⟨(div_pos zero_lt_one den).le, (div_le_one den).2 large⟩,⟨le_rfl, zero_le_one⟩,
      (lt_div_iff₀ den).2 (by linarith), val, ?_, ?_⟩
    · simp only [and_true]; rw [div_eq_iff den.ne', one_mul, eq_comm]
    · intro x hx y hy; let u := utilities a b x y
      have bound : z ≤ min u.1 u.2 → x=t ∧ y=0 := by
        rintro high; obtain ⟨h1, h2⟩ := le_min_iff.mp high
        have m := mul_le_mul_of_nonneg_left h1 positive.le
        have n := mul_le_mul_of_nonneg_left h2 pa.le
        have e := calc1 x y; change b * u.1 + a * u.2=_ at e
        have yy : y=0 := by
          by_contra ne; nlinarith only [m, n, e, v,
            mul_pos (sub_pos.mpr pref) (lt_of_le_of_ne hy.1 (Ne.symm ne))]
        have equal : u.1=z := by
          by_contra ne; rw [yy, mul_zero, sub_zero] at e
          nlinarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 (Ne.symm ne)) positive, n, e, v]
        change a * x + (1 - a) * y=z at equal; rw [yy, mul_zero, add_zero] at equal
        exact ⟨mul_left_cancel₀ pa.ne' (show a * x=a * t by rw [equal]; dsimp [z, t]; ring), yy⟩
      have exactV (h : x=t ∧ y=0) : min u.1 u.2=z := by dsimp [u]; rw [h.1, h.2, val]; simp
      exact ⟨le_of_not_gt (fun gt => gt.not_ge (exactV (bound gt.le)).le),
        bound, fun h => (exactV h).ge⟩
  · simp only [X, Y, V, ite_eq_right large]
    let z := (1 - b) / (2 - a - b); let t := (1 - a - b) / (2 - a - b)
    have v : z * (2 - a - b)=1 - b := div_mul_cancel₀ _ den2.ne'
    have t1 : t * (2 - a - b)=1 - a - b := div_mul_cancel₀ _ den2.ne'
    have val : utilities a b 1 t=(z, z) := by
      apply Prod.ext <;> dsimp [utilities, z, t] <;> field_simp [den2.ne'] <;> ring
    refine ⟨⟨zero_le_one, le_rfl⟩,⟨div_nonneg (by linarith) den2.le,
      (div_le_one den2).2 (by linarith)⟩,
      (lt_div_iff₀ den2).2 (by linarith), val, ?_, ?_⟩
    · have nz : 0 < t := div_pos (by linarith) den2
      exact iff_of_false (fun h => nz.ne' h.2) (fun h => large h.ge)
    · intro x hx y hy; let u := utilities a b x y
      have bound : z ≤ min u.1 u.2 → x=1 ∧ y=t := by
        rintro high; obtain ⟨h1, h2⟩ := le_min_iff.mp high
        have m := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr sb.le)
        have n := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr small.le)
        have e := calc2 x y; change (1 - b) * u.1 + (1 - a) * u.2=_ at e
        have xx : x=1 := by
          by_contra ne; nlinarith only [m, n, e, v,
            mul_pos (sub_pos.mpr pref) (sub_pos.mpr (lt_of_le_of_ne hx.2 ne))]
        have equal : u.2=z := by
          by_contra ne; rw [xx, sub_self, mul_zero, sub_zero] at e
          nlinarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne h2 (Ne.symm ne))
            (sub_pos.mpr small), m, e, v]
        change b * (1 - x) + (1 - b) * (1 - y)=z at equal
        rw [xx, sub_self, mul_zero, zero_add] at equal
        have yv : (1 - b) * (1 - t)=z := by dsimp [t, z]; field_simp [den2.ne']; ring
        have h := mul_left_cancel₀ (sub_pos.mpr sb).ne' (equal.trans yv.symm)
        exact ⟨xx, by linarith only [h]⟩
      have exactV (h : x=1 ∧ y=t) : min u.1 u.2=z := by dsimp [u]; rw [h.1, h.2, val]; simp
      exact ⟨le_of_not_gt (fun gt => gt.not_ge (exactV (bound gt.le)).le),
        bound, fun h => (exactV h).ge⟩

end MathlibExt.GameTheory.EquitableTwoGoodFrontier
