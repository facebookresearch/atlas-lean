/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Passing the right to raise the stake -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AcceptedStakeRaise

/-- **Final-move value to the owner of the raise right.** At a unit of standing
stake let $x$ be the owner's expected signed payoff from playing to completion.
The owner can stay or double; the opponent then chooses between conceding the
standing unit and accepting the doubled lottery. All payoffs are zero-sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares actions from
continuation payoffs. The stake and concession protocol are specified here. -/
def last (x : ℝ) := max x (min 1 (2 * x))

/-- **Transferring a redouble right raises the threshold for doubling now.** Before the
public update the owner's expected unit payoff is $m$. It moves to $m-d$ or $m+d$ with equal
probability, where $1/4<d<1/2$ and $0≤m≤1-d$. Waiting keeps the final raise right. Compare
waiting with two opening doubles. In each, the opponent may refuse by conceding the standing
unit. One double locks the bet; the other gives the opponent the final right at two units. The
thresholds satisfy $0≤(1-d)/3<(1+d)/5≤1-d$. With the lock, doubling is strictly better than
waiting exactly when $m>(1-d)/3$, and the two tie exactly when $m=(1-d)/3$. With the transfer,
doubling is strictly better exactly when $m>(1+d)/5$, and the two tie exactly when
$m=(1+d)/5$. The locked double is strictly better than waiting, and waiting strictly better than
the transferred double, exactly when $(1-d)/3<m<(1+d)/5$. For such $m$ the opponent strictly
prefers to accept either double ($2m<1$, and the accepted transfer is worth less than $1$ to the
owner). There the locked double is worth exactly $d-m$ more to the owner than the transferred
one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, motivates comparison of
later choices first. The two thresholds and strict acceptance band are derived here. -/
theorem threshold (d : ℝ) (step : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) :
    let L := (1 - d) / 3; let H := (1 + d) / 5; let I := Set.Icc (0 : ℝ) (1 - d)
    let wait := fun m => (last (m - d) + last (m + d)) / 2
    let locked := fun m : ℝ => min 1 (2 * m)
    let accept := fun m => -(last (d - m) + last (-(m + d)))
    let pass := fun m => min 1 (accept m)
    L ∈ I ∧ H ∈ I ∧ L<H ∧
      (∀ m ∈ I, (wait m<locked m ↔ L<m) ∧ (wait m=locked m ↔ m=L) ∧
        (wait m<pass m ↔ H<m) ∧ (wait m=pass m ↔ m=H) ∧
        (pass m<wait m ∧ wait m<locked m ↔ m ∈ Set.Ioo L H)) ∧
      ∀ m ∈ Set.Ioo L H, accept m<1 ∧ 2 * m<1 ∧ locked m - pass m=d - m := by
  intro L H I wait locked accept pass
  have dl := step.1; have dh := step.2
  have val x : last x=(if x<0 then x else if x<1 / 2 then 2 * x else max 1 x) := by
    dsimp [last]; split_ifs <;> grind
  have f m (hm : m ∈ I) : wait m=(if m<d then
      (if m + d<1 / 2 then (3 * m + d) / 2 else (m - d + 1) / 2) else (2 * (m - d) + 1) / 2) := by
    have lo := hm.1; have hi := hm.2; dsimp [wait]; rw [val, val]; split_ifs <;> grind
  have g m (hm : m ∈ I) : accept m=(if m<d then 3 * m - d else 2 * m) := by
    have lo := hm.1; have hi := hm.2; dsimp [accept]; rw [val, val]; split_ifs <;> grind
  have il : L ∈ I := by dsimp [I, L]; constructor <;> linarith
  have ih : H ∈ I := by dsimp [I, H]; constructor <;> linarith
  have lh : L<H := by dsimp [L, H]; linarith
  refine ⟨il, ih, lh, ?_, ?_⟩
  · intro m hm; have lo := hm.1; have hi := hm.2
    dsimp only [pass, locked]; rw [f _ hm, g _ hm]; dsimp only [L, H, Set.mem_Ioo]
    clear val f g il ih lh
    simp only [min_def]; split_ifs <;> grind
  · intro m hm; have mi : m ∈ I := ⟨il.1.trans hm.1.le, hm.2.le.trans ih.2⟩
    have v := g m mi; have below : m<d := by dsimp [H] at hm; linarith [hm.2]
    rw [ite_eq_left below] at v; have hi : 2 * m<1 := by linarith
    have a : accept m<1 := by linarith only [v, below, hi]
    dsimp only [pass, locked]; rw [min_eq_right hi.le, min_eq_right a.le]
    exact ⟨a, hi, by linarith only [v]⟩

end MathlibExt.GameTheory.AcceptedStakeRaise
