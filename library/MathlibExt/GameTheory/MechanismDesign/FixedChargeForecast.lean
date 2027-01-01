/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Discontinuous corrections of a published probability forecast -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FixedChargeForecast

/-- **Forecast loss with asymmetric editing costs.** The earlier published probability
is $r$, the true event probability is $p$, and the proposed report is $x$. Expected
quadratic loss *in excess of reporting the truth without charges* is $(x-p)^2$. A changed
report costs a fixed $F$ plus $2a$ per unit upward or $2b$ per unit downward; leaving the
report untouched costs nothing. The two slopes need not agree.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, evaluates outcome-dependent
forecast scores. The fixed and variable correction charges are defined here. -/
def loss (r p F a b x : ℝ) := (x - p) ^ 2 + if x=r then 0 else
  F + 2 * a * max 0 (x - r) + 2 * b * max 0 (r - x)

/-- **Inaction, jumps and ties under a fixed revision charge.** Assume $r,p\in[0,1]$,
$F>0$ and $a,b\ge 0$. Let $z$ be the desired signed correction after its directional rate:
$p-r-a$ above $r+a$, $p-r+b$ below $r-b$,
and zero in between. The best achievable loss is the old loss less $\max(0,z^2-F)$.
The old report is optimal exactly when $z^2≤F$. The only possible optimal *changed*
report is $r+z$, attained exactly when $F≤z^2$. In particular a willingness to revise
jumps by at least $\sqrt F$, and equality gives two distinct optimal reports. No clipping
at zero or one is needed when the prior report and true probability are both legal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 293, compares reports by expected
score. The inaction band and correction size with editing costs are proved here. -/
theorem corrections (r p F a b : ℝ) (prior : r ∈ Set.Icc 0 1) (truth : p ∈ Set.Icc 0 1)
    (fixed : 0 < F) (up : 0 ≤ a) (down : 0 ≤ b) :
    let z := max 0 (p - r - a) - max 0 (r - p - b)
    let best := (r - p) ^ 2 - max 0 (z ^ 2 - F)
    r + z ∈ Set.Icc 0 1 ∧ IsLeast {v | ∃ x ∈ Set.Icc 0 1, loss r p F a b x=v} best ∧
      (∀ x ∈ Set.Icc 0 1, loss r p F a b x=best ↔
        (x=r ∧ z ^ 2 ≤ F) ∨ (x=r + z ∧ F ≤ z ^ 2)) ∧
      (F ≤ z ^ 2 → Real.sqrt F ≤ |z| ∧ r + z ≠ r) := by
  intro z best
  let smooth := fun x : ℝ => (x - p) ^ 2 + 2 * a * max 0 (x - r) + 2 * b * max 0 (r - x)
  have proj x : (r - p) ^ 2 - z ^ 2 + (x - (r + z)) ^ 2 ≤ smooth x := by
    dsimp [z, smooth]; simp only [max_def]; split_ifs <;>
      first | linarith | nlinarith [mul_nonneg (by positivity : 0 ≤ a + b) (abs_nonneg (x - r))]
  have att : smooth (r + z)=(r - p) ^ 2 - z ^ 2 := by
    rcases le_or_gt (p - r) a with l|l
    · rw [show z= -max 0 (r - p - b) by dsimp [z]; rw [max_eq_left (by linarith)]; ring]
      rcases le_or_gt (r - p) b with m|m
      · rw [max_eq_left (by linarith : r - p - b ≤ 0)]; simp [smooth]
      · rw [max_eq_right (by linarith : 0 ≤ r - p - b)]; dsimp [smooth]
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · have m : r - p - b ≤ 0 := by linarith
      rw [show z=p - r - a by dsimp [z]; rw [max_eq_left m, max_eq_right (by linarith)]; ring]
      dsimp [smooth]; rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have inrange : r + z ∈ Set.Icc 0 1 := by
    dsimp [z]; simp only [max_def]; rcases prior with ⟨l, h⟩; rcases truth with ⟨u, v⟩
    split_ifs <;> constructor <;> linarith
  have base : loss r p F a b r=(r - p) ^ 2 := by simp [loss]
  have edit x (ne : x ≠ r) : loss r p F a b x=smooth x + F := by simp [smooth, loss, ne]; ring
  have least x : best ≤ loss r p F a b x := by
    rcases eq_or_ne x r with e|ne
    · rw [e, base]; dsimp [best]; linarith [le_max_left 0 (z ^ 2 - F)]
    · rw [edit x ne]; dsimp [best]
      linarith [proj x, sq_nonneg (x - (r + z)), le_max_right 0 (z ^ 2 - F)]
  have jump (enough : F ≤ z ^ 2) : Real.sqrt F ≤ |z| ∧ r + z ≠ r := by
    constructor
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt enough
    · intro e; have h : z=0 := by linarith
      rw [h] at enough; nlinarith
  have opt x : loss r p F a b x=best ↔ (x=r ∧ z ^ 2 ≤ F) ∨ (x=r + z ∧ F ≤ z ^ 2) := by
    rcases eq_or_ne x r with e|ne
    · rw [e, base]; dsimp [best]; rcases le_or_gt (z ^ 2) F with h | h
      · simp [h]
      · have k := (jump h.le).2; rw [max_eq_right (sub_pos.mpr h).le]; grind
    · rw [edit x ne]; simp only [ne, false_and, false_or]; constructor
      · intro e; dsimp [best] at e
        have nonneg := le_max_right 0 (z ^ 2 - F); have h := proj x
        have same : x=r + z := by
          by_contra diff; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
        rw [same, att] at e; exact ⟨same, by linarith [le_max_left 0 (z ^ 2 - F)]⟩
      · rintro ⟨e, h⟩; rw [e, att]; dsimp [best]; rw [max_eq_right (sub_nonneg.mpr h)]; ring
  refine ⟨inrange,⟨?_, by rintro _ ⟨x, _, rfl⟩; exact least x⟩, fun x _ => opt x, jump⟩
  rcases le_total (z ^ 2) F with h | h
  · exact ⟨r, prior, (opt r).2 (.inl ⟨rfl, h⟩)⟩
  · exact ⟨r + z, inrange, (opt _).2 (.inr ⟨rfl, h⟩)⟩

end MathlibExt.GameTheory.FixedChargeForecast
