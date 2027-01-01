/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A price-protection promise and the peak in total rebates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriceProtectionRebates

/-- **Spot contribution net of price-protection payments.** Fresh demand at price $q$
is $b(A-q)$ on the legal interval from unit cost $c$ to choke price $A$. A mass $h$ of
earlier buyers was promised a refund of any drop below $P$. Sunk revenue from earlier
purchases is omitted. At $q=P$ no rebate is due; prices above $P$ do not generate a
payment from the earlier buyers to the seller.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.2, p. 91, discusses price choice.
The net spot contribution under a markdown guarantee is defined here. -/
def net (A b c P h q : ℝ) := b * (q - c) * (A - q) - h * max 0 (P - q)

/-- **A larger protected cohort can receive less cashback in total.** Assume $b>0$,
so demand has slope $-b$. Assume nonnegative unit cost and $m=(A+c)/2<P≤A$.
For $h≥0$ protected buyers
the unique spot price is $\min(P,m+h/(2b))$. Put $B=b(P-m)$. Aggregate refunds peak
uniquely at $h=B$, at amount $B^2/(2b)$, and vanish at every $h≥2B$ and at $h=0$.
Inside $[0,2B]$ two masses have the same rebate bill exactly when they coincide or sum
to $2B$. This is a statement about the total refund bill; the refund per buyer is
nonincreasing throughout, including beyond the no-markdown threshold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.5.2, p. 91, concerns pricing.
The effect of previously protected purchases on later prices and rebates is proved here. -/
theorem cashback (A b c P : ℝ) (slope : 0 < b) (cost : 0 ≤ c) (margin : c < A)
    (promise : (A + c) / 2 < P) (choke : P ≤ A) :
    let m := (A + c) / 2; let B := b * (P - m); let Q := fun h : ℝ => min P (m + h / (2 * b))
    let R := fun h : ℝ => h * (P - Q h)
    0 < B ∧ 0 ≤ Q 0 ∧ (∀ h ≥ 0, Q h ∈ Set.Icc c A ∧ ∀ q ∈ Set.Icc c A,
      net A b c P h q ≤ net A b c P h (Q h) ∧ (net A b c P h q=net A b c P h (Q h) ↔ q=Q h)) ∧
      R B=B ^ 2 / (2 * b) ∧ (∀ h ≥ 0, R h ≤ R B ∧ (R h=R B ↔ h=B) ∧ (R h=0 ↔ h=0 ∨ 2 * B ≤ h)) ∧
      ∀ h ∈ Set.Icc (0 : ℝ) (2 * B),∀ k ∈ Set.Icc (0 : ℝ) (2 * B), R h=R k ↔ h=k ∨ h + k=2 * B := by
  intro m B Q R
  have mp : c < m := by dsimp [m]; linarith
  have pp : m < P := promise
  have bp : 0 < B := mul_pos slope (sub_pos.mpr pp); have den : 0 < 2 * b := by linarith
  let raw := fun q : ℝ => b * (q - c) * (A - q)
  have gap q z : raw z - raw q=b * (q - z) ^ 2 + 2 * b * (m - z) * (z - q) := by
    dsimp [raw, m]; ring
  have openBelow (h : ℝ) : m + h / (2 * b) ≤ P ↔ h ≤ 2 * B := by
    rw [← le_sub_iff_add_le', div_le_iff₀ den]; dsimp [B]
    constructor <;> intro e <;> linarith only [e]
  have Rlow h (l : h ≤ 2 * B) : R h=h * (2 * B - h) / (2 * b) := by
    dsimp [R, Q]; rw [min_eq_right ((openBelow _).2 l)]; dsimp [B]; field_simp [slope.ne']; ring
  have Rhigh h (g : 2 * B ≤ h) : R h=0 := by
    have z : P ≤ m + h / (2 * b) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ den]; dsimp [B] at g; linarith only [g]
    dsimp [R, Q]; rw [min_eq_left z, sub_self, mul_zero]
  have peak : R B=B ^ 2 / (2 * b) := by rw [Rlow B (by linarith)]; ring
  refine ⟨bp, le_min (cost.trans (mp.trans pp).le) (by simpa using cost.trans mp.le),
    ?_, peak, ?_, ?_⟩
  · intro h nh; let t := m + h / (2 * b); have eq := div_mul_cancel₀ h den.ne'
    have z : (t - m) * (2 * b)=h := by dsimp [t]; linarith only [eq]
    have pos : c ≤ t := by dsimp [t]; linarith [div_nonneg nh den.le]
    refine ⟨⟨le_min (mp.trans pp).le pos, (min_le_left ..).trans choke⟩, ?_⟩
    intro q _; by_cases same : q=Q h
    · simp [same]
    · have strict : net A b c P h q < net A b c P h (Q h) := by
        have upper : net A b c P h q ≤ raw q + h * (q - P) := by
          dsimp [net, raw]; nlinarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (P - q)) nh]
        rcases le_or_gt t P with l|g
        · have id : Q h=t := min_eq_right l; rw [id] at same ⊢
          change _ < raw t - h * max 0 (P - t); rw [max_eq_right (sub_nonneg.mpr l)]
          nlinarith only [upper, gap q t, mul_pos slope (sq_pos_of_ne_zero (sub_ne_zero.mpr same)),
            show (q - t) * ((t - m) * (2 * b) - h)=0 by rw [z]; ring]
        · have id : Q h=P := min_eq_left g.le; rw [id] at same ⊢
          change _ < raw P - h * max 0 (P - P); simp only [sub_self, max_self, mul_zero, sub_zero]
          rcases lt_or_gt_of_ne same with l|l
          · have der : 0 ≤ h + 2 * b * (m - P) := by nlinarith only [z, mul_pos den (sub_pos.mpr g)]
            nlinarith only [upper, gap q P, mul_nonneg der (sub_nonneg.mpr l.le),
              mul_pos slope (sq_pos_of_ne_zero (sub_ne_zero.mpr same))]
          · have rawBound : net A b c P h q ≤ raw q := by
                dsimp [net, raw]; linarith [mul_nonneg nh (le_max_left 0 (P - q))]
            nlinarith only [rawBound, gap q P,
              mul_pos (mul_pos den (sub_pos.mpr pp)) (sub_pos.mpr l),
              mul_pos slope (sq_pos_of_ne_zero (sub_ne_zero.mpr same))]
      exact ⟨strict.le, iff_of_false strict.ne same⟩
  · intro h nh; rcases le_or_gt h (2 * B) with lo|hi
    · have diff : R B - R h=(h - B) ^ 2 / (2 * b) := by rw [peak, Rlow h lo]; ring
      refine ⟨by linarith only [diff, div_nonneg (sq_nonneg (h - B)) den.le], ?_, ?_⟩
      · constructor
        · intro eq; by_contra ne
          linarith only [eq, diff, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) den]
        · rintro rfl; rfl
      · rw [Rlow h lo, div_eq_zero_iff, mul_eq_zero]; grind
    · rw [Rhigh h hi.le, peak]; have positive := div_pos (sq_pos_of_pos bp) den
      exact ⟨positive.le, iff_of_false positive.ne (by intro e; linarith),
        iff_of_true rfl (Or.inr hi.le)⟩
  · intro h hh k hk; rw [Rlow h hh.2, Rlow k hk.2, div_left_inj₀ den.ne']
    have fact : h * (2 * B - h) - k * (2 * B - k)=(h - k) * (2 * B - (h + k)) := by ring
    constructor
    · intro eq; rw [eq, sub_self] at fact; rcases mul_eq_zero.mp fact.symm with l|l <;> grind
    · rintro (rfl|eq); · rfl
      rw [eq, sub_self, mul_zero] at fact; linarith only [fact]

end MathlibExt.GameTheory.PriceProtectionRebates
