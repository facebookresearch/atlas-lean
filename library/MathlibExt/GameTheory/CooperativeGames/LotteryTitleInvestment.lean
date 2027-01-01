/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Investment incentives when the fallback title is randomized -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LotteryTitleInvestment

/-- **Net returns after specific investment and a public ownership lottery.** Efforts
$x,y≥0$ cost $x^2/2,y^2/2$. Agreement creates $Ax+By$; the fallback asset yields $vx+wy$
only to the title holder. Upon agreement the parties split equally the surplus over
fallback. The title is drawn after investment and favors the first party with chance
$p$. The expected payoffs below include fallback entitlements and subtract effort costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives a bargaining
objective. The equal split is given; title and efforts are defined here. -/
def net (A B v w p x y : ℝ) := let F := v * x + w * y; let gain := (A * x + B * y - F) / 2
  (p * F + gain - x ^ 2 / 2, (1 - p) * F + gain - y ^ 2 / 2)

/-- **Random title can outperform giving control permanently to either investor.**
Assume $0<v<A$ and $0<w<B$. Neither fallback productivity exceeds its cooperative
counterpart. With probability $p∈[0,1]$, the unique Nash efforts are
$X=A/2+(p-1/2)v$ and $Y=B/2-(p-1/2)w$. Assume also $|vA-wB|<v^2+w^2$. The unique
ownership probability maximizing the resulting joint net return is strictly interior,
$P=1/2+(vA-wB)/(2(v^2+w^2))$. In particular it strictly beats both deterministic titles.
The joint production realized at each equilibrium strictly exceeds fallback production.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, concerns bargaining
from disagreement. The effort response and optimal post-investment lottery are proved here. -/
theorem title (A B v w : ℝ) (av : v ∈ Set.Ioo 0 A) (bw : w ∈ Set.Ioo 0 B)
    (balance : |v * A - w * B| < v ^ 2 + w ^ 2) :
    let X := fun p : ℝ => A / 2 + (p - 1 / 2) * v; let Y := fun p : ℝ => B / 2 - (p - 1 / 2) * w
    let W := fun p => let z := net A B v w p (X p) (Y p); z.1 + z.2
    let I := Set.Icc (0 : ℝ) 1; let H := v ^ 2 + w ^ 2; let P := 1 / 2 + (v * A - w * B) / (2 * H)
    (∀ p ∈ I,∀ x y : ℝ, (0≤x ∧ 0≤y ∧
      (∀ z≥0, (net A B v w p z y).1 ≤ (net A B v w p x y).1) ∧
      (∀ z≥0, (net A B v w p x z).2 ≤ (net A B v w p x y).2)) ↔ x=X p ∧ y=Y p) ∧
      (∀ p ∈ I, v * X p + w * Y p<A * X p + B * Y p) ∧ P ∈ Set.Ioo 0 1 ∧
      (∀ p ∈ I, W p ≤ W P ∧ (W p=W P ↔ p=P)) ∧ W 0 < W P ∧ W 1 < W P := by
  intro X Y W I H P
  have hpos : 0<H := add_pos (sq_pos_of_pos av.1) (sq_pos_of_pos bw.1)
  have eff p (hp : p ∈ I) : 0<X p ∧ 0<Y p := by
    dsimp [X, Y]; constructor
    · nlinarith only [av.2, mul_nonneg hp.1 av.1.le]
    · nlinarith only [bw.2, mul_nonneg (sub_nonneg.mpr hp.2) bw.1.le]
  have fx p x y : (net A B v w p (X p) y).1 - (net A B v w p x y).1=(x - X p) ^ 2 / 2 := by
    dsimp [net, X]; ring
  have fy p x y : (net A B v w p x (Y p)).2 - (net A B v w p x y).2=(y - Y p) ^ 2 / 2 := by
    dsimp [net, Y]; ring
  have den : 0<2 * H := by linarith
  have ep : (P - 1 / 2) * (2 * H)=v * A - w * B := by dsimp [P]; field_simp; ring
  have inside : P ∈ Set.Ioo 0 1 := by
    obtain ⟨lo, hi⟩ := abs_lt.mp balance; dsimp only [P]; constructor
    · have l : -(1 / 2 : ℝ)<(v * A - w * B) / (2 * H) :=
        (lt_div_iff₀ den).2 (by dsimp [H]; linarith)
      linarith only [l]
    · have u : (v * A - w * B) / (2 * H)<1 / 2 := (div_lt_iff₀ den).2 (by dsimp [H]; linarith)
      linarith only [u]
  have diff p : W P - W p=H * (p - P) ^ 2 / 2 := by
    dsimp [W, net, X, Y, H] at ep ⊢; linear_combination (p - P) / 2 * ep
  have strict p (ne : p≠P) : W p<W P := by
    nlinarith only [diff p, mul_pos hpos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  refine ⟨?_, ?_, inside, ?_, strict _ inside.1.ne, strict _ inside.2.ne'⟩
  · intro p hp x y; obtain ⟨px, py⟩ := eff p hp; constructor
    · rintro ⟨_, _, ox, oy⟩; constructor
      · by_contra ne; nlinarith only [fx p x y, ox _ px.le, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · by_contra ne; nlinarith only [fy p x y, oy _ py.le, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro ⟨rfl, rfl⟩; refine ⟨px.le, py.le, ?_, ?_⟩
      · intro z _; linarith only [fx p z (Y p), sq_nonneg (z - X p)]
      · intro z _; linarith only [fy p (X p) z, sq_nonneg (z - Y p)]
  · intro p hp; obtain ⟨px, py⟩ := eff p hp
    nlinarith only [mul_pos (sub_pos.mpr av.2) px, mul_pos (sub_pos.mpr bw.2) py]
  · intro p _; rcases eq_or_ne p P with rfl|ne
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨(strict _ ne).le, iff_of_false (strict _ ne).ne ne⟩

end MathlibExt.GameTheory.LotteryTitleInvestment
