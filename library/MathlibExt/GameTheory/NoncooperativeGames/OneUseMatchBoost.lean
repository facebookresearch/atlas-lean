/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Spending one boost in a first-to-two series -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OneUseMatchBoost

/-- **Series title probability with date-specific win chances.** Play independent
matches until a team has two wins. Its probabilities of winning the three dates,
if reached, are $a,b,c$ from its own perspective. A win in the first match leaves
two chances to get a second; a loss requires victories on both later dates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
random choices. The series and its match chances are specified here. -/
def win (a b c : ℝ) := a * (b + (1 - b) * c) + (1 - a) * b * c

/-- **One boost is worth most when a fairly even series still has unequal later dates.**
Start with match chances $1/2,1/2+u,1/2-u$, where $0≤u≤1/2$. One use adds $d$ to
a match probability, with $0≤d≤1/2-u$. Among fixed dates opening use is optimal.
If use can depend on the first result, it is optimal to save it, spend on the
second date after an opening win, and otherwise save for the third. The gain over
the best precommitted date is $du(1-2u)$. It is at most $1/27$, attained exactly
at $u=1/6,d=1/3$. When $0<u<1/2$ and $d>0$, neither the opening policy nor any
other deterministic follow-up policy ties this score-contingent policy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies independent
play. The comparison of boost dates and the sharp value of flexibility are derived here. -/
theorem premium (u d : ℝ) (un : 0 ≤ u) (uh : u ≤ 1 / 2) (dn : 0 ≤ d) (dh : d ≤ 1 / 2 - u) :
    let b := 1 / 2 + u; let c := 1 / 2 - u; let first := win (1 / 2 + d) b c
    let late := fun (l t : Bool) =>
      (if l then win 1 (b + d) c else win 1 b (c + d)) / 2+
      (if t then win 0 (b + d) c else win 0 b (c + d)) / 2
    let best := late true false
    late true true≤first ∧ late false false≤first ∧ first≤best ∧
      (∀ l t, late l t≤best) ∧ best - first=d * u * (1 - 2 * u) ∧
      best - first≤1 / 27 ∧ (best - first=1 / 27 ↔ u=1 / 6 ∧ d=1 / 3) ∧
        (0<u → u<1 / 2 → 0<d → first<best ∧ ∀ l t, late l t=best ↔ l=true ∧ t=false) := by
  intro b c first late best
  have f : best - first=d * u * (1 - 2 * u) := by dsimp [best, late, first, b, c, win]; ring
  have realdiff := mul_nonneg (mul_nonneg dn un) (show 0≤1 - 2 * u by linarith)
  have second : first - late true true=2 * d * u ^ 2 := by dsimp [first, late, b, c, win]; ring
  have third : first - late false false=2 * d * u ^ 2 := by dsimp [first, late, b, c, win]; ring
  have tw : 0≤2 * d * u ^ 2 := by positivity
  have loss l t : best - late l t=(if l then 0 else d * u) + (if t then d * u else 0) := by
    cases l <;> cases t <;> dsimp [best, late, b, c, win] <;> ring
  have cap : 1 / 27 - (1 / 2 - u) * u * (1 - 2 * u)=(u - 1 / 6) ^ 2 * (4 / 3 - 2 * u) := by ring
  have hpos : 0<4 / 3 - 2 * u := by linarith
  have m := mul_le_mul_of_nonneg_right dh (mul_nonneg un (show 0≤1 - 2 * u by linarith))
  refine ⟨by linarith only [second, tw], by linarith only [third, tw],
    by linarith only [f, realdiff],
    ?_, f, ?_, ?_, ?_⟩
  · intro l t; have h := loss l t; cases l <;> cases t
    all_goals simp only [Bool.false_eq_true,↓reduceIte] at h
    all_goals nlinarith only [h, mul_nonneg dn un]
  · nlinarith only [f, cap, m, mul_nonneg (sq_nonneg (u - 1 / 6)) hpos.le]
  · constructor
    · intro h; have x : u=1 / 6 := by
        by_contra ne
        nlinarith only [f, cap, h, m, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) hpos]
      exact ⟨x, by rw [x] at f; linarith only [f, h]⟩
    · rintro ⟨x, y⟩; rw [f, x, y]; norm_num
  · intro up small dp; have prod := mul_pos dp up
    refine ⟨by nlinarith only [f, mul_pos prod (show 0<1 - 2 * u by linarith)], ?_⟩
    intro l t; have h := loss l t; cases l <;> cases t
    all_goals norm_num at h ⊢; first | rfl | intro eq; linarith only [eq, h, prod]


end MathlibExt.GameTheory.OneUseMatchBoost
