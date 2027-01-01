/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What two optimal markdowns disclose about a return market -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StrategicReturnMarkdown

/-- **Expected receipts for two posted prices when early shoppers can wait.** Early values
have unit density on $[0,1]$ and late values have density $m$ on $[0,h]$. Each buyer wants
at most one unit, knows both prices and maximizes expected undiscounted value minus payment,
with outside payoff zero. Every waiting type can return with conditional probability $t$.
On the menu range below, with $0<t<1$, first price $p$ and clearance price $q$, the
indifference threshold between buying now and waiting is $x=(p-tq)/(1-t)$. The expected
masses of early, returning and new late sales are $1-x$, $t(x-q)$ and $m(h-q)$, respectively.
The seller has no costs, inventory constraints or discounting.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
payoffs. The buyer response and the second sales cohort are specified here. -/
def receipts (t m h p q : ℝ) :=
  let x := (p - t * q) / (1 - t)
  p * (1 - x) + q * (t * (x - q) + m * (h - q))

/-- **Doubling late demand identifies a strategic return market from optimal prices.**
Let $0<t<1$, $m>0$ and $1/2≤h<1$. Compare every markdown with $0≤q≤h$ and
$q≤p≤1-t+tq$. The unique best clearance price is $Q=(t+mh)/(2(t+m))$ and the
initial price is $P=(1-t)/2+tQ$. The discount gap identifies $t$ from these two
prices even without knowing $m,h$. Keeping the return chance and valuation ceiling
fixed, double the late density and observe the new optimal clearance price $Q'$.
With $u=1-2Q$ and $v=1-2Q'$, one has $u<v<2u$. The old density equals
$t(2u-v)/(2(v-u))$, and the old clearance price then identifies $h$. No observations
of purchases, actual returns, or individual valuations are needed for these formulas.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The optimal-price identification experiment is derived here. -/
theorem experiments (t m h : ℝ) (patience : t ∈ Set.Ioo 0 1) (density : 0 < m)
    (ceiling : h ∈ Set.Ico (1 / 2) 1) :
    let Q := fun s : ℝ => (t + s * h) / (2 * (t + s)); let P := fun s : ℝ => (1 - t) / 2 + t * Q s
    let legal := fun p q : ℝ => q ∈ Set.Icc 0 h ∧ q≤p ∧ p≤1 - t + t * q
    (∀ s>0, legal (P s) (Q s) ∧ ∀ p q, legal p q →
      receipts t s h p q≤receipts t s h (P s) (Q s) ∧
        (receipts t s h p q=receipts t s h (P s) (Q s) ↔ p=P s ∧ q=Q s)) ∧
      let u := 1 - 2 * Q m; let v := 1 - 2 * Q (2 * m)
      0<u ∧ u<v ∧ v<2 * u ∧ t=(1 / 2 - P m) / (1 / 2 - Q m) ∧
        m=t * (2 * u - v) / (2 * (v - u)) ∧ h=(2 * Q m * (t + m) - t) / m := by
  intro Q P legal; have tp := patience.1; have tn := sub_pos.mpr patience.2
  have hl := ceiling.1; have hh := ceiling.2
  have norm s (sp : 0<s) : Q s * (2 * (t + s))=t + s * h := div_mul_cancel₀ _ (by positivity)
  have small s (sp : 0<s) : Q s<1 / 2 := by
    apply (div_lt_iff₀ (show 0<2 * (t + s) by positivity)).2
    nlinarith only [mul_pos sp (sub_pos.mpr hh)]
  constructor
  · intro s sp; have ql := small s sp; have qn : 0<Q s := by
      apply div_pos _ (by positivity); nlinarith only [tp, mul_nonneg sp.le (show 0≤h by linarith)]
    refine ⟨⟨⟨qn.le, ql.le.trans hl⟩, ?_, ?_⟩, ?_⟩
    · dsimp [P]; nlinarith only [mul_nonneg tn.le (sub_nonneg.mpr ql.le)]
    · dsimp [P]; linarith only [tn]
    intro p q _; let x := (p - t * q) / (1 - t)
    have px : x * (1 - t)=p - t * q := div_mul_cancel₀ _ tn.ne'
    have gap : receipts t s h (P s) (Q s) - receipts t s h p q=
        (1 - t) * (x - 1 / 2) ^ 2 + (t + s) * (q - Q s) ^ 2 := by
      have first : (P s - t * Q s) / (1 - t)=1 / 2 := by dsimp [P]; field_simp [tn.ne']; ring
      dsimp only [receipts]; rw [first]
      change _ - (p * (1 - x) + q * (t * (x - q) + s * (h - q)))=_
      dsimp only [P]; nlinarith only [px, congrArg (fun z : ℝ => z * x) px, norm s sp,
        congrArg (fun z : ℝ => z * q) (norm s sp), congrArg (fun z : ℝ => z * Q s) (norm s sp)]
    have l := mul_nonneg tn.le (sq_nonneg (x - 1 / 2))
    have r := mul_nonneg (add_pos tp sp).le (sq_nonneg (q - Q s))
    refine ⟨by linarith only [l, r, gap], ?_, ?_⟩
    · intro eq; have qq : q=Q s := by
        by_contra no
        linarith only [gap, l, eq, mul_pos (add_pos tp sp) (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
      have xx : x=1 / 2 := by
        by_contra no
        linarith only [gap, r, eq, mul_pos tn (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
      refine ⟨?_, qq⟩; rw [qq, xx] at px; dsimp [P]; nlinarith only [px]
    · rintro ⟨rfl, rfl⟩; rfl
  · intro u v; have u0 : u * (t + m)=m * (1 - h) := by dsimp [u]; linarith only [norm m density]
    have v0 : v * (t + 2 * m)=2 * m * (1 - h) := by
      dsimp [v]; linarith only [norm (2 * m) (by positivity)]
    have up : 0<u := by dsimp [u]; linarith only [small m density]
    have eq : (v - u) * (t + 2 * m)=u * t := by nlinarith only [u0, v0]
    have gt : u<v := sub_pos.mp (pos_of_mul_pos_left (eq ▸ mul_pos up tp) (by positivity))
    have cap : v<2 * u := by
      by_contra no; nlinarith only [eq, mul_nonneg (show 0≤v - 2 * u by linarith) tp.le,
        mul_pos density (sub_pos.mpr gt)]
    refine ⟨up, gt, cap, (eq_div_iff (sub_pos.mpr (small m density)).ne').2 ?_,
      (eq_div_iff (show 0<2 * (v - u) by linarith).ne').2 ?_, (eq_div_iff density.ne').2 ?_⟩
    · dsimp [P]; ring
    · nlinarith only [eq]
    · nlinarith only [norm m density]

end MathlibExt.GameTheory.StrategicReturnMarkdown
