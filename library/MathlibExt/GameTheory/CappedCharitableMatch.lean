/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Donations at the exhaustion point of a matching grant -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedCharitableMatch
open Real

/-- **Donor payoff under a capped linear match.** Other funding is $E>0$. A donor giving
$x≥0$ values total funding logarithmically with weight $v>0$ and pays its own donation.
A sponsor adds $m$ per unit donated through gift size $C>0$, and nothing on the excess.
The matching grant therefore contributes $m\min(x,C)$, not a retroactive lump sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, discusses public project value.
The capped donation match and donor preferences are defined here. -/
def payoff (E v m C x : ℝ) := v * log (E + x + m * min x C) - x

/-- **Unique donation and the interval of exact match exhaustion.** Write $z=v-E/(1+m)$
for the unconstrained stationary point under an unlimited match; the desired nonnegative
gift then is $\max(0,z)$. The actual donation is zero if
$z≤0$, is $z$ when $0<z≤C$, and otherwise is the larger of $C$ and $v-E-mC$. In particular
it stays exactly at $C$ throughout $v-(1+m)C≤E≤(1+m)(v-C)$, including both endpoints.
The donor stops giving entirely exactly for $E≥(1+m)v$. These statements require a
strictly positive matching rate and strictly positive preexisting funds, avoiding a log
at zero. The upper and lower ranges include gifts respectively below and above the cap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, concerns public projects.
The donation response and match-exhaustion interval are proved here. -/
theorem donation (E v m C : ℝ) (funds : 0 < E) (value : 0 < v) (rate : 0 < m) (cap : 0 < C) :
    let z := v - E / (1 + m); let q := if z ≤ C then max 0 z else max C (v - E - m * C)
    0 ≤ q ∧ (∀ y, 0 ≤ y → payoff E v m C y ≤ payoff E v m C q ∧
      (payoff E v m C y=payoff E v m C q ↔ y=q)) ∧
      (q=C ↔ v - (1 + m) * C ≤ E ∧ E ≤ (1 + m) * (v - C)) ∧ (q=0 ↔ (1 + m) * v ≤ E) := by
  intro z q
  let G := fun x : ℝ => E + x + m * min x C
  have plus : 0 < 1 + m := by linarith
  have center : z * (1 + m)=v * (1 + m) - E := by dsimp [z]; field_simp
  have nq : 0 ≤ q := by dsimp [q]; split_ifs <;> grind
  have pos x (nn : 0 ≤ x) : 0 < G x := by
    dsimp [G]; nlinarith [mul_nonneg rate.le (le_min nn cap.le)]
  have mono : StrictMono G := by
    intro a b h; dsimp [G]; linarith [mul_le_mul_of_nonneg_left (min_le_min_right C h.le) rate.le]
  have slope y (ny : 0 ≤ y) : v * (G y - G q) ≤ G q * (y - q) := by
    have hi : G y ≤ E + (1 + m) * y := by
      dsimp [G]; nlinarith [mul_le_mul_of_nonneg_left (min_le_left y C) rate.le]
    have lo : G y ≤ E + m * C + y := by
      dsimp [G]; linarith [mul_le_mul_of_nonneg_left (min_le_right y C) rate.le]
    by_cases less : z ≤ C
    · have x : q=max 0 z := by simp [q, less]
      rcases le_total z 0 with neg|positive
      · rw [x, max_eq_left neg]; have g0 : G 0=E := by simp [G, min_eq_left cap.le]
        rw [g0, sub_zero]
        have h : v * (1 + m) ≤ E := by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg plus.le]
        nlinarith only [mul_le_mul_of_nonneg_left hi value.le, mul_le_mul_of_nonneg_right h ny]
      · rw [x, max_eq_right positive]
        have gz : G z=v * (1 + m) := by dsimp [G]; rw [min_eq_left less]; linarith
        rw [gz]; nlinarith only [mul_le_mul_of_nonneg_left hi value.le, congrArg (v*·) center]
    · rcases le_total (v - E - m * C) C with below|above
      · have x : q=C := by simp [q, less, max_eq_left below]
        rw [x]; have gC : G C=E + (1 + m) * C := by dsimp [G]; rw [min_self]; ring
        have upper : G C ≤ v * (1 + m) := by
          rw [gC]; nlinarith [mul_nonneg (by linarith : 0 ≤ z - C) plus.le]
        have lower : v ≤ G C := by rw [gC]; linarith
        rcases le_total y C with l|h
        · nlinarith only [mul_le_mul_of_nonneg_left hi value.le, gC,
            congrArg (v*·) gC, mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr l)]
        · nlinarith only [mul_le_mul_of_nonneg_left lo value.le, gC,
            congrArg (v*·) gC, mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr h)]
      · have x : q=v - E - m * C := by simp [q, less, max_eq_right above]
        have g : G q=v := by dsimp [G]; rw [x, min_eq_right above]; ring
        rw [g, x]; nlinarith only [mul_le_mul_of_nonneg_left lo value.le]
  refine ⟨nq, ?_, ?_, ?_⟩
  · intro y ny; by_cases same : y=q
    · simp [same]
    · have ne : G y / G q ≠ 1 := by
        intro e; apply same; apply mono.injective
        simpa using (div_eq_iff (pos q nq).ne').1 e
      have loglt := log_lt_sub_one_of_pos (div_pos (pos y ny) (pos q nq)) ne
      rw [log_div (pos y ny).ne' (pos q nq).ne'] at loglt
      have h := mul_lt_mul_of_pos_right loglt (pos q nq)
      rw [sub_mul (G y / G q), div_mul_cancel₀ _ (pos q nq).ne', one_mul] at h
      have strict : payoff E v m C y < payoff E v m C q := by
        change v * log (G y) - y < v * log (G q) - q; by_contra! bad
        nlinarith only [mul_lt_mul_of_pos_left h value, slope y ny,
          mul_le_mul_of_nonneg_right bad (pos q nq).le]
      exact ⟨strict.le, by grind⟩
  · have equiv : C ≤ z ↔ E ≤ (1 + m) * (v - C) := by
      rw [← mul_le_mul_iff_left₀ plus, center]; constructor <;> intro h <;> linarith
    have gap : v - E - m * C < z := by
      have h := mul_pos (div_pos funds plus) rate
      have go : E / (1 + m) * (1 + m)=E := div_mul_cancel₀ _ plus.ne'
      dsimp [z]; nlinarith [mul_pos rate cap]
    rw [← equiv]; dsimp [q]; split_ifs <;> grind
  · have equiv : z ≤ 0 ↔ (1 + m) * v ≤ E := by
      rw [← mul_le_mul_iff_left₀ plus, center, zero_mul]; constructor <;> intro h <;> linarith
    rw [← equiv]; dsimp [q]; split_ifs <;> grind

end MathlibExt.GameTheory.CappedCharitableMatch
