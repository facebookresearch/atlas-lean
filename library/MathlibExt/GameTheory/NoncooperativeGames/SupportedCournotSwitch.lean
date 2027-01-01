/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Multiple industry outputs under a guaranteed producer price -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SupportedCournotSwitch

/-- **Operating profit with a public producer-price guarantee.** Two firms choose
nonnegative quantities $x,y$. Consumers pay the clearing price $A-x-y$, but a public
payment covers any shortfall below $F$ for every unit sold. Each firm pays one third
of its squared quantity in costs. Profit is the larger of its market and guaranteed
revenues, less its own cost. The other firm's profit uses the same rule with $x,y$
exchanged. This is a producer guarantee, not a minimum consumer price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The output decisions and public price supplement are defined here. -/
def profit (A F x y : ℝ) := max (F * x - x ^ 2 / 3) ((A - x - y) * x - x ^ 2 / 3)

/-- **The welfare ranking of two price-support equilibria can reverse.**
 Fix $F>0$ and $3F<A<7F/2$. Among all nonnegative real output profiles the
only pure equilibria are symmetric: each firm produces either $3A/11$ or $3F/2$.
At the first quantity the guarantee is inactive. At the second the positive clearing
price is below the guarantee. Counting gross consumer benefit less production costs,
with public payments treated as transfers, the larger output is socially better
exactly when $A>22F/7$, and the two are equally good at equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns best replies.
The simultaneous equilibria and welfare reversal are derived here. -/
theorem markets (A F : ℝ) (floorPos : 0 < F) (band : 3 * F < A ∧ A < 7 * F / 2) :
    let L := 3 * A / 11; let U := 3 * F / 2
    let best := fun x y : ℝ => 0≤x ∧ ∀ z≥0, profit A F z y≤profit A F x y
    let W := fun x : ℝ => A * (2 * x) - (2 * x) ^ 2 / 2 - 2 * x ^ 2 / 3
    (∀ x y, best x y ∧ best y x ↔ (x=L ∧ y=L) ∨ (x=U ∧ y=U)) ∧
      L<U ∧ F<A - 2 * L ∧ A - 2 * U ∈ Set.Ioo 0 F ∧ (W L<W U ↔ 22 * F / 7<A) ∧
      (W L=W U ↔ A=22 * F / 7) := by
  intro L U best W
  let m := fun y : ℝ => max 0 (A - y); let d := fun y : ℝ => 3 * m y / 8
  let B := 3 * F ^ 2 / 4; let C := fun y : ℝ => 3 * (m y) ^ 2 / 16
  have up : 0<U := by dsimp [U]; linarith
  have fp z : B - (F * z - z ^ 2 / 3)=(z - U) ^ 2 / 3 := by dsimp [B, U]; ring
  have mp z y (nn : 0≤z) : (A - z - y) * z - z ^ 2 / 3≤C y ∧
      ((A - z - y) * z - z ^ 2 / 3=C y ↔ z=d y) := by
    rcases le_or_gt (A - y) 0 with l|g
    · dsimp [d, C, m]; rw [max_eq_left l]; constructor
      · nlinarith only [mul_nonpos_of_nonpos_of_nonneg l nn, sq_nonneg z]
      · constructor
        · intro e; by_contra ne; simp only [mul_zero, zero_div] at ne
          nlinarith only [e, mul_nonpos_of_nonpos_of_nonneg l nn, sq_pos_of_ne_zero ne]
        · rintro rfl; ring
    · dsimp [d, C, m]; rw [max_eq_right g.le]; constructor
      · nlinarith only [sq_nonneg (z - 3 * (A - y) / 8)]
      · constructor
        · intro h; by_contra ne; nlinarith only [h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        · rintro rfl; ring
  have dn y : 0≤d y := by dsimp [d, m]; positivity
  have opt x y : best x y ↔ (C y≤B ∧ x=U) ∨ (B≤C y ∧ x=d y) := by
    have bound z (nz : 0≤z) : profit A F z y≤max B (C y) := by
      apply max_le_max _ (mp z y nz).1; nlinarith only [fp z, sq_nonneg (z - U)]
    have hi : B≤profit A F U y := by
      apply le_trans _ (le_max_left ..); nlinarith only [fp U]
    have lo : C y≤profit A F (d y) y := ((mp _ y (dn y)).2.2 rfl).ge.trans (le_max_right ..)
    constructor
    · rintro ⟨nn, w⟩; have b := hi.trans (w U up.le); have c := lo.trans (w _ (dn y))
      dsimp [profit] at b c
      rcases le_total ((A - x - y) * x - x ^ 2 / 3) (F * x - x ^ 2 / 3) with q|q
      · rw [max_eq_left q] at b c; left; refine ⟨by nlinarith only [c, fp x, sq_nonneg (x - U)], ?_⟩
        by_contra ne; nlinarith only [b, fp x, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rw [max_eq_right q] at b c; exact Or.inr ⟨b.trans (mp x y nn).1,
          (mp x y nn).2.1 (le_antisymm (mp x y nn).1 c)⟩
    · rintro (⟨h, rfl⟩|⟨h, rfl⟩)
      · exact ⟨up.le, fun z nz => (bound z nz).trans ((max_le le_rfl h).trans hi)⟩
      · exact ⟨dn _, fun z nz => (bound z nz).trans
          ((max_le h le_rfl).trans lo)⟩
  have small : C U<B := by
    dsimp [C, m, U, B]; rw [max_eq_right (by linarith only [floorPos, band.1])]
    nlinarith only [mul_pos (show 0<2 * F - (A - 3 * F / 2) by linarith only [band.2])
      (show 0<2 * F + (A - 3 * F / 2) by linarith only [floorPos, band.1])]
  have large : B<C L := by
    dsimp [C, m, L, B]; rw [max_eq_right (by linarith only [floorPos, band.1])]
    nlinarith only [mul_pos (show 0<A - 3 * A / 11 - 2 * F by linarith only [band.1, floorPos])
      (show 0<A - 3 * A / 11 + 2 * F by linarith only [band.1, floorPos])]
  have du x (h : best x U) : x=U :=
    ((opt ..).1 h).elim And.right (fun v => False.elim (small.not_ge v.1))
  have dl : d L=L := by
    dsimp [L, d, m]; rw [max_eq_right (by linarith only [band.1, floorPos])]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; constructor
    · rintro ⟨bx, byy⟩; by_cases xu : x=U
      · subst x; exact Or.inr ⟨rfl, du _ byy⟩
      by_cases yu : y=U
      · subst y; exact Or.inr ⟨du _ bx, rfl⟩
      have X := (((opt ..).1 bx).resolve_left (fun z => xu z.2)).2
      have Y := (((opt ..).1 byy).resolve_left (fun z => yu z.2)).2
      have pos t (z : 0≤t) : d t<A := by
        dsimp [d, m]; rcases le_total (A - t) 0 with h | h
        · rw [max_eq_left h]; linarith only [band.1, floorPos]
        · rw [max_eq_right h]; linarith only [band.1, floorPos, z]
      have xA := X.trans_lt (pos y byy.1); have yA := Y.trans_lt (pos x bx.1)
      dsimp [d, m] at X Y; rw [max_eq_right (sub_nonneg.mpr yA.le)] at X
      rw [max_eq_right (sub_nonneg.mpr xA.le)] at Y; dsimp [L]
      exact Or.inl ⟨by linarith only [X, Y], by linarith only [X, Y]⟩
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> constructor <;> apply (opt ..).2
      all_goals first | exact Or.inr ⟨large.le, dl.symm⟩ | exact Or.inl ⟨small.le, rfl⟩
  · dsimp [L, U]; linarith only [band.2, floorPos]
  · dsimp [L]; linarith only [band.1, floorPos]
  · dsimp [U]; constructor <;> linarith only [band.1, band.2, floorPos]
  all_goals
    have diff : W U - W L=((U - L) * (14 / 11)) * (A - 22 * F / 7) := by
      dsimp [W, U, L]; ring
  all_goals
    have factor : 0<(U - L) * (14 / 11) :=
      mul_pos (by dsimp [U, L]; linarith only [band.2, floorPos]) (by norm_num)
  · rw [← sub_pos, diff, mul_pos_iff_of_pos_left factor, sub_pos]
  · constructor
    · intro e; rw [e, sub_self] at diff
      exact sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_left factor.ne')
    · intro e; rw [e, sub_self, mul_zero] at diff; linarith only [diff]

end MathlibExt.GameTheory.SupportedCournotSwitch
