/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Re-entry into default under an increasing rescue ceiling -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RescueCapDefault

/-- **Private payoff with two equally likely funding needs.** Before the obligation is
known the firm sets aside $z$ units, between zero and four, at cost $8z-z^2$. A public
facility supplies any remaining gap up to $h$. Completing the project yields 24 in
either state, including at exact coverage, and default yields zero. The facility is
not charged to the firm. The two possible obligations are one and four.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes assets
and claims. The reserve decision and contingent rescue arrangement are defined here. -/
def net (h z : ℝ) := (if 1≤z + h then 12 else 0) + (if 4≤z + h then 12 else 0) - (8 * z - z ^ 2)

/-- **More rescue capacity can make default appear and then disappear.** For $0≤h<4$,
the only possible optimal reserves are the smallest amounts that cover just the low
obligation or both obligations. Below $1/2$ only full coverage is optimal; between
$1/2$ and two the unique optimum defaults in the high state. Beyond two only full
coverage is optimal again. At either boundary both reserve choices maximize payoff.
Thus default risk changes from zero to one half and back to zero as the public ceiling
rises, although increasing the ceiling never harms a firm holding reserves fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns limited
assets. The reserve response and its two default-risk switches are proved here. -/
theorem reserves (h : ℝ) (cap : h ∈ Set.Ico 0 4) :
    let l := max 0 (1 - h); let b := 4 - h
    let I := Set.Icc (0 : ℝ) 4; let best := fun z => z ∈ I ∧ ∀ t ∈ I, net h t≤net h z
    l + h<4 ∧ 4=b + h ∧ l<b ∧ ∀ z, best z ↔
      (z=b ∧ (h≤1 / 2 ∨ 2≤h)) ∨ (z=l ∧ 1 / 2≤h ∧ h≤2) := by
  intro l b I best
  have lb : l<b := by dsimp [l, b]; grind [cap.2]
  have li : l ∈ I := ⟨le_max_left .., by dsimp [l]; grind [cap.1]⟩
  have bi : b ∈ I := ⟨by dsimp [b]; linarith only [cap.2], by dsimp [b]; linarith only [cap.1]⟩
  let C := fun z : ℝ => 8 * z - z ^ 2
  have mono x y (xy : x<y) (hi : y≤4) : C x<C y := by
    dsimp [C]; nlinarith only [mul_pos (sub_pos.mpr xy) (show 0<8 - x - y by linarith)]
  have el : net h l=12 - C l := by dsimp [net, C, l]; split_ifs <;> grind [cap.2]
  have eb : net h b=24 - C b := by dsimp [net, C, b]; norm_num
  have lp : 0<net h l := by
    rw [el]; have le : l≤1 := by dsimp [l]; grind [cap.1]
    dsimp [C]; nlinarith only [le, sq_nonneg l]
  have strict z (hz : z ∈ I) (ne : z≠l) (nb : z≠b) : net h z<max (net h l) (net h b) := by
    by_cases under : z<l
    · apply lt_of_lt_of_le _ (le_max_left ..)
      have off : z + h<1 := by
        have v := lt_max_iff.mp under
        rcases v with no|yes
        · exact (no.not_ge hz.1).elim
        · linarith only [yes]
      have cost : 0≤C z := by
        dsimp [C]; nlinarith only [mul_nonneg hz.1 (show 0≤8 - z by linarith only [hz.2])]
      have zz : net h z= -C z := by
        dsimp [net, C]; rw [ite_eq_right off.not_ge, ite_eq_right (by linarith only [off])]; ring
      linarith only [zz, cost, lp]
    · rcases lt_or_gt_of_ne nb with before|after
      · apply lt_of_lt_of_le _ (le_max_left ..); rw [el]
        have on : 1≤z + h := by
          have v := (le_max_right (0 : ℝ) (1 - h)).trans (le_of_not_gt under)
          linarith only [v]
        have off : z + h<4 := by dsimp [b] at before; linarith
        dsimp [net]; rw [ite_eq_left on, ite_eq_right off.not_ge]; dsimp [C]
        linarith only [mono l z (lt_of_le_of_ne (le_of_not_gt under) ne.symm) hz.2]
      · apply lt_of_lt_of_le _ (le_max_right ..); rw [eb]
        have on : 4≤z + h := by dsimp [b] at after; linarith
        dsimp [net]; rw [ite_eq_left (by linarith only [on]), ite_eq_left on]; dsimp [C]
        linarith only [mono b z after hz.2]
  have compare : (net h l≤net h b ↔ h≤1 / 2 ∨ 2≤h) ∧ (net h b≤net h l ↔ 1 / 2≤h ∧ h≤2) := by
    rw [el, eb]; by_cases one : h≤1
    · dsimp [b, l, C]; rw [max_eq_right (by linarith only [one])]
      constructor <;> constructor <;> grind
    · dsimp [b, l, C]; rw [max_eq_left (by linarith only [one])]
      have hp : 0<h + 2 := by linarith only [one]
      rcases lt_trichotomy h 2 with lo|eq|hi
      · have neg := mul_neg_of_neg_of_pos (sub_neg.mpr lo) hp; constructor <;> constructor <;> grind
      · subst h; norm_num
      · have pos := mul_pos (sub_pos.mpr hi) hp; constructor <;> constructor <;> grind
  have upper t (ht : t ∈ I) : net h t≤max (net h l) (net h b) := by
    by_cases eq : t=l
    · rw [eq]; exact le_max_left ..
    · by_cases eb : t=b
      · rw [eb]; exact le_max_right ..
      · exact (strict _ ht eq eb).le
  refine ⟨by dsimp [b] at lb; linarith, by dsimp [b]; ring, lb, ?_⟩; intro z; constructor
  · intro win; by_cases ez : z=b
    · left; exact ⟨ez, compare.1.1 (ez ▸ win.2 _ li)⟩
    · have eq : z=l := by
        by_contra ne; exact (strict _ win.1 ne ez).not_ge (max_le (win.2 _ li) (win.2 _ bi))
      exact Or.inr ⟨eq, compare.2.1 (eq ▸ win.2 _ bi)⟩
  · rintro (⟨eq, good⟩|⟨eq, good⟩) <;> subst z
    · exact ⟨bi, fun t ht => (upper t ht).trans (max_le (compare.1.2 good) le_rfl)⟩
    · exact ⟨li, fun t ht => (upper t ht).trans (max_le le_rfl (compare.2.2 good))⟩

end MathlibExt.GameTheory.RescueCapDefault
