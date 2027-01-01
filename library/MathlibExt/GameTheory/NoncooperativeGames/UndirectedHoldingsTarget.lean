/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Industry output when only total cross-ownership is visible -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UndirectedHoldingsTarget

/-- **Total industry output for the stipulated linear system in net demand units.**
Two identical quantity producers face unit inverse-demand slope. Each puts its own profit
plus a specified fraction of the other firm's profit into its objective. Write $0<s<1$
for the sum of the directed fractions and $0≤a≤s$ for the first; the second is $s-a$.
At net intercept $x≥0$, take the two linear quantity response equations as the operating
model. The solution is interior only for $x>0$. Aggregate output depends on the ownership
split through the product of the two weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The linear responses and the ownership disclosure are specified here. -/
def industry (s a x : ℝ) := x * ((2 - s) / (3 - s - a * (s - a)))

/-- **Observing only total cross-holdings leaves a sharp unavoidable target error.**
Suppose $0<s<1$, both directed fractions are nonnegative and only their sum is
reported. A regulator may choose any one nonnegative net intercept for all splits,
aiming at positive industry output $T$. The response equations uniquely fix total
output. The least and greatest responses per unit intercept, $l,h$, occur at a
one-way holding and an equal split. A budget $d$ for absolute error at intercept
$x$ works exactly when $T-d≤lx$ and $hx≤T+d$. The best error is $T(h-l)/(h+l)$,
strictly positive; only intercept $2T/(h+l)$ attains it. The two named splits give
opposite errors of exactly this size. This does not require observing firm outputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The uniform policy target under direction-blind reporting is derived here. -/
theorem policy (s T : ℝ) (shares : s ∈ Set.Ioo 0 1) (target : 0 < T) :
    let l := (2 - s) / (3 - s); let h := (2 - s) / (3 - s - s ^ 2 / 4)
    let X := 2 * T / (h + l); let E := T * (h - l) / (h + l)
    let ok := fun x d : ℝ => ∀ a ∈ Set.Icc 0 s,|industry s a x - T|≤d
    (∀ a ∈ Set.Icc (0 : ℝ) s,∀ x u v : ℝ, 2 * u + (1 + a) * v=x → (1 + s - a) * u + 2 * v=x →
      u + v=industry s a x) ∧
      (∀ x≥0,∀ d, ok x d ↔ T - d≤l * x ∧ h * x≤T + d) ∧
      0<E ∧ industry s 0 X=T - E ∧ industry s (s / 2) X=T + E ∧
      (∀ d, (∃ x≥0, ok x d) ↔ E≤d) ∧ ∀ x≥0, ok x E ↔ x=X := by
  intro l h X E ok; let num := 2 - s; let D := fun a => 3 - s - a * (s - a)
  have u : 0<num := by dsimp [num]; linarith only [shares.2]
  have small : 0<3 - s - s ^ 2 / 4 := by
    have v := mul_pos (sub_pos.mpr shares.2) (show 0<1 + s by linarith only [shares.1])
    nlinarith only [v, shares.2]
  have den a (inside : a ∈ Set.Icc 0 s) : 3 - s - s ^ 2 / 4≤D a ∧ D a≤3 - s := by
    dsimp [D]; exact ⟨by nlinarith only [sq_nonneg (a - s / 2)],
      by nlinarith only [mul_nonneg inside.1 (sub_nonneg.mpr inside.2)]⟩
  have lp : 0<l := div_pos u (by linarith only [shares.2])
  have lh : l<h := div_lt_div_of_pos_left u small (by nlinarith only [sq_pos_of_pos shares.1])
  have hp := lp.trans lh; have total := add_pos hp lp
  have left x : industry s 0 x=l * x := by dsimp [industry, l]; ring
  have right x : industry s (s / 2) x=h * x := by dsimp [industry, h]; ring_nf
  have half : s / 2 ∈ Set.Icc (0 : ℝ) s :=
    ⟨by linarith only [shares.1], by linarith only [shares.1]⟩
  have span x (nn : 0≤x) d : ok x d ↔ T - d≤l * x ∧ h * x≤T + d := by
    constructor
    · intro law; have z := abs_le.mp (law 0 ⟨le_rfl, shares.1.le⟩); have w := abs_le.mp (law _ half)
      rw [left] at z; rw [right] at w; exact ⟨by linarith only [z.1], by linarith only [w.2]⟩
    · rintro ⟨low, high⟩ a ha; have e := den a ha; have dp := small.trans_le e.1
      have a1 := div_le_div_of_nonneg_left u.le dp e.2
      have a2 := div_le_div_of_nonneg_left u.le small e.1
      change |x * (num / D a) - T|≤d; apply abs_le.mpr
      exact ⟨by linarith only [mul_le_mul_of_nonneg_right a1 nn, low],
        by linarith only [mul_le_mul_of_nonneg_right a2 nn, high]⟩
  have balance : l * X=T - E ∧ h * X=T + E := by
    dsimp [X, E]; constructor <;> field_simp [total.ne'] <;> ring
  have xp : 0<X := div_pos (by positivity) total
  have ep : 0<E := div_pos (mul_pos target (sub_pos.mpr lh)) total
  refine ⟨?_, span, ep, by rw [left, balance.1], by rw [right, balance.2], ?_, ?_⟩
  · intro a ha x y z r q; have dp := small.trans_le (den a ha).1
    change y + z=x * (num / D a); rw [← mul_div_assoc]; apply (eq_div_iff dp.ne').2
    dsimp [D, num]; linear_combination (1 - s + a) * r + (1 - a) * q
  · intro d; constructor
    · rintro ⟨x, nn, law⟩; obtain ⟨low, high⟩ := (span x nn d).1 law
      apply (div_le_iff₀ total).2
      nlinarith only [mul_le_mul_of_nonneg_left low hp.le, mul_le_mul_of_nonneg_left high lp.le]
    · intro de; refine ⟨X, xp.le, (span X xp.le d).2 ?_⟩; rw [balance.1, balance.2]
      constructor <;> linarith
  · intro x nn; rw [span x nn E,← balance.1,← balance.2]
    rw [mul_le_mul_iff_of_pos_left lp, mul_le_mul_iff_of_pos_left hp]
    exact ⟨fun h => le_antisymm h.2 h.1,
      fun e => e ▸ ⟨le_rfl, le_rfl⟩⟩

end MathlibExt.GameTheory.UndirectedHoldingsTarget
