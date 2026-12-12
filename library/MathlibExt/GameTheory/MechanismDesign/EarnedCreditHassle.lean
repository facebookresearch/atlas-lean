/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Anticipated return credit and a fixed redemption hassle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EarnedCreditHassle

/-- **Two-visit profit change at a fixed first-visit purchase cutoff.** Each original purchaser
has a second purchase opportunity at price $0\le q\le 1$; take $h\ge 0$ and $0\le f\le q$.
Conditional on each shopper's first-visit information, willingness to pay on return is uniform
on $[0,1]$. Shoppers value expected surplus one for one.
A credit with
face $f$ can be used only by a returning first purchaser. Redeeming costs that shopper
$h$; at $f≤h$ the credit is ignored, including ties. For $h<f≤q$, let $t=f-h$. Raise
the initial price by the expected gain in the shopper's return surplus so the original
first-visit cutoff stays fixed. The retailer's return-unit cost is $c$. Profit change
is per original purchaser and includes the change in cash receipts on the second visit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, describes fixed
posted-price revenue. The two-visit credit and redemption convention are defined here. -/
def gain (q c h f : ℝ) := if f ≤ h then 0 else
  let t := f - h
  ((1 - q) * t + t ^ 2 / 2) + (q - f - c) * (1 - q + t) - (q - c) * (1 - q)

/-- **A profitable return credit must cover the hassle on existing purchasers.** Assume
$0≤c$, $0<h$, $c+h<q<1$. Write $u=q-c-h>0$ and $G=u^2/2-h(1-q)$. For an active
credit the sole best face value is $q-c$, and every other active face $f$ loses
$(f-(q-c))^2/2$ relative to it. The overall best gain is $\max(0,G)$, attained by any
inactive credit if $G≤0$, by the best active one if $G≥0$, and by both at equality.
Among active credits nonnegative gains occur exactly when $G≥0$ and the distance to
$q-c$ is at most $\sqrt{2G}$. No positive return uptake or initial price increase is
assumed for a credit with face no greater than its hassle cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, concerns posted
prices. The credit threshold after first-price adjustment is derived here. -/
theorem earn (q c h : ℝ) (cost : 0 ≤ c) (friction : 0 < h) (spread : c + h < q)
    (market : q < 1) :
    let f := q - c; let G := (q - c - h) ^ 2 / 2 - h * (1 - q); let best := max 0 G
    (∀ x ∈ Set.Ioc h q, gain q c h f - gain q c h x=(x - f) ^ 2 / 2) ∧
      IsGreatest (gain q c h '' Set.Icc 0 q) best ∧
      (∀ x ∈ Set.Icc 0 q, gain q c h x=best ↔ (x ≤ h ∧ G ≤ 0) ∨ (x=f ∧ 0 ≤ G)) ∧
      (∀ x ∈ Set.Ioc h q, 0 ≤ gain q c h x ↔ 0 ≤ G ∧ (x - f) ^ 2 ≤ 2 * G) ∧
      (∀ x, h < x → (0 < (1 - q) * (x - h) + (x - h) ^ 2 / 2)) := by
  intro f G best
  have active : h < f := by dsimp [f]; linarith
  have box : f ∈ Set.Icc 0 q := ⟨(friction.trans active).le, sub_le_self _ cost⟩
  have form x (a : h < x) : gain q c h x=G - (x - f) ^ 2 / 2 := by
    dsimp [gain, G, f]; rw [ite_eq_right (not_le.mpr a)]; ring
  have peak : gain q c h f=G := by rw [form _ active, sub_self]; ring
  have inactive x (a : x ≤ h) : gain q c h x=0 := by simp [gain, a]
  have leG x (hx : h < x) : gain q c h x ≤ G := by rw [form _ hx]; linarith only [sq_nonneg (x - f)]
  refine ⟨fun x hx => by rw [peak, form _ hx.1]; ring,⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases le_total G 0 with neg|pos
    · exact ⟨0,⟨le_rfl, (friction.trans active).le.trans box.2⟩,
        (inactive 0 friction.le).trans (max_eq_left neg).symm⟩
    · exact ⟨f, box, peak.trans (max_eq_right pos).symm⟩
  · rintro _ ⟨x, _, rfl⟩; rcases le_or_gt x h with a|a
    · rw [inactive _ a]; exact le_max_left ..
    · exact (leG _ a).trans (le_max_right ..)
  · intro x _; rcases le_or_gt x h with a|a
    · rw [inactive _ a]; have n : x ≠ f := by linarith
      dsimp [best]; grind
    · rw [form _ a]; dsimp [best]; constructor
      · intro e; have le := le_max_right (0 : ℝ) G; have nn := le_max_left (0 : ℝ) G
        have sq : (x - f) ^ 2=0 := by linarith only [e, le, sq_nonneg (x - f)]
        exact Or.inr ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp sq), by linarith only [e, sq, nn]⟩
      · rintro (⟨u, _⟩|⟨rfl, hg⟩)
        · linarith
        · rw [sub_self, max_eq_right hg]; ring
  · intro x a; rw [form _ a.1]; constructor
    · intro z; constructor <;> linarith only [z, sq_nonneg (x - f)]
    · rintro ⟨_, z⟩; linarith only [z]
  · intro x more; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr market) (sub_pos.mpr more))
      (by positivity)

end MathlibExt.GameTheory.EarnedCreditHassle
