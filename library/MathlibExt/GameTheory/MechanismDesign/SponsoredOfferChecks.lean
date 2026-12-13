/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sponsoring the outside quote when an incumbent may match -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SponsoredOfferChecks

/-- **Outside buyer's expected gain before its entry expense.** The buyer values
an asset at $v$ and tenders a price $z$ in the unit interval. An incumbent may
match after its independent uniform use value is drawn. The outsider buys with
probability $z$ and receives a fixed check $w$ if it buys or $l$ if the incumbent
buys. The seller collects the tendered price in either case.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The sale and the two conditional checks are specified here. -/
def gain (v w l z : ℝ) := z * (v - z + w) + (1 - z) * l

/-- **Paying the successful outsider alone suffices whenever sponsorship can break even.**
Let $0<v<1$ and let $h²$ be the nonnegative entry expense, with $h≥0$. A launched
sale must leave the bidder at least its expense at its chosen best quote. With
$m=(1+v)/4$, it can be launched without a net loss exactly when $h≤2m$. In this
region the unique receipt-maximizing quote is $Q=\max(m,h)$, attained with checks
$2Q-v$ on buying and zero on being preempted. Net receipts are $4mQ-2Q²$. Above
the threshold even allowing arbitrary nonnegative checks in both outcomes cannot
save the sale. Participation permits indifference and a seller may decline to launch.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
payoff comparison. The sponsorship threshold and optimum are derived here. -/
theorem sponsor (v h : ℝ) (value : v ∈ Set.Ioo (0 : ℝ) 1) (expense : 0 ≤ h) :
    let I := Set.Icc (0 : ℝ) 1; let m := (1 + v) / 4; let Q := max m h
    let sale := fun w l z => 0≤w ∧ 0≤l ∧ z ∈ I ∧ h ^ 2≤gain v w l z ∧
      ∀ y ∈ I, gain v w l y≤gain v w l z
    let net := fun w l z : ℝ => z - (z * w + (1 - z) * l); let M := 4 * m * Q - 2 * Q ^ 2
    ((∃ w l z, sale w l z ∧ 0≤net w l z) ↔ h≤2 * m) ∧
      (h≤2 * m → sale (2 * Q - v) 0 Q ∧ net (2 * Q - v) 0 Q=M ∧
        ∀ w l z, sale w l z → net w l z≤M ∧ (net w l z=M → z=Q)) := by
  intro I m Q sale net M
  have mp : 0<m := by dsimp [m]; linarith [value.1]
  have vm : 4 * m=1 + v := by dsimp [m]; ring
  have half : 2 * m<1 := by linarith [value.2]
  have mq : m≤Q := le_max_left ..; have hq : h≤Q := le_max_right ..
  have bounds w l z (ok : sale w l z) : net w l z≤4 * m * z - 2 * z ^ 2 ∧
      net w l z≤4 * m * z - z ^ 2 - h ^ 2 := by
    obtain ⟨_, ln, iz, pay, best⟩ := ok
    have sum : net w l z + gain v w l z=4 * m * z - z ^ 2 := by dsimp [net, gain]; rw [vm]; ring
    refine ⟨?_, by linarith only [sum, pay]⟩
    rcases lt_or_eq_of_le iz.1 with pos|e
    · have marginal : 2 * z≤v + w - l := by
        by_contra! bad; let d := min z ((2 * z - (v + w - l)) / 2)
        have dp : 0<d := lt_min pos (by linarith)
        have dz : d≤z := min_le_left ..; have da : d≤(2 * z - (v + w - l)) / 2 := min_le_right ..
        have move := best (z - d) ⟨by linarith, by linarith [iz.2]⟩; dsimp [gain] at move
        nlinarith only [move, mul_pos dp (show 0<2 * z - (v + w - l) - d by linarith)]
      dsimp [net]; rw [vm]; nlinarith only [ln, mul_le_mul_of_nonneg_left marginal pos.le]
    · rw [← e]; dsimp [net]; linarith only [ln]
  have implement (ok : h≤2 * m) : sale (2 * Q - v) 0 Q ∧ net (2 * Q - v) 0 Q=M ∧ 0≤M := by
    have high : Q≤2 * m := max_le (by linarith) ok
    have positive : 0<Q := mp.trans_le mq
    have pay : gain v (2 * Q - v) 0 Q=Q ^ 2 := by dsimp [gain]; ring
    refine ⟨⟨by linarith [value.2], le_rfl,⟨positive.le, high.trans half.le⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [pay]; nlinarith only [mul_self_le_mul_self expense hq]
    · intro y _; dsimp [gain]; nlinarith only [sq_nonneg (y - Q)]
    · dsimp [net, M]; rw [vm]; ring
    · dsimp [M]; nlinarith only [mul_nonneg positive.le (sub_nonneg.mpr high)]
  constructor
  · constructor
    · rintro ⟨w, l, z, ok, positive⟩; by_contra! tooHigh
      have b := (bounds _ _ _ ok).2
      nlinarith only [b, positive, sq_nonneg (z - 2 * m),
        mul_pos (sub_pos.mpr tooHigh) (show 0<h + 2 * m by linarith)]
    · intro hle; obtain ⟨good, pay, cash⟩ := implement hle
      exact ⟨_, _, _, good, pay ▸ cash⟩
  · intro hle; obtain ⟨good, pay, _⟩ := implement hle
    refine ⟨good, pay, ?_⟩; intro w l z ok; obtain ⟨a, b⟩ := bounds _ _ _ ok
    have strict (ne : z≠Q) : net w l z<M := by
      rcases le_total h m with lo|mid
      · have atM : Q=m := max_eq_left lo; rw [atM] at ne; dsimp [M]; rw [atM]
        nlinarith only [a, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · have atH : Q=h := max_eq_right mid; rw [atH] at ne; dsimp [M]; rw [atH]
        rcases lt_or_gt_of_ne ne with smaller|larger
        · nlinarith only [b, mul_pos (sub_pos.mpr smaller) (show 0<4 * m - h - z by linarith)]
        · nlinarith only [a, mul_pos (sub_pos.mpr larger) (show 0<z + h - 2 * m by linarith)]
    by_cases eq : z=Q
    · rw [eq] at a; exact ⟨eq ▸ a, fun _ => eq⟩
    · exact ⟨(strict eq).le, fun e => False.elim ((strict eq).ne e)⟩

end MathlibExt.GameTheory.SponsoredOfferChecks
