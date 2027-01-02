/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Matching award frequencies under additive and proportional preferences -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BidPreferenceLoss
open MeasureTheory

/-- **Extra first-supplier awards and lost surplus under a score preference.** Scores
are two independent uniforms on $[0,1]$ and determine real surplus. For either rule take
$h\in[0,1]$. Initially the higher score wins. With an additive preference $h$, reverse any
first-supplier loss of margin at most $h$. For $0\le z\le1$ the score gap $z$ has one-sided
density $1-z$. With a proportional preference $h$, the first supplier instead needs only
$(1-h)$ times the second score;
conditional on the second score $z$, rescued first scores occupy an interval of length
$hz$. Count these extra wins and integrate their forgone score differences. Ties on
lines of zero area do not affect either statistic.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparison. The two fixed-score preference rules are specified here. -/
def readings (additive : Bool) (h : ℝ) : ℝ × ℝ := if additive then
  (∫ z in (0 : ℝ)..h, 1 - z,∫ z in (0 : ℝ)..h, z * (1 - z)) else
  (∫ z in (0 : ℝ)..1, h * z,∫ z in (0 : ℝ)..1, (h * z) ^ 2 / 2)

/-- **Matching award shares has its largest surplus penalty at seven eighths.**
For preferences in $[0,1]$, a proportional fraction $k$ matches an additive credit
$h$ in award frequency precisely when $k=2h-h^2$. On this calibration the proportional
rule loses $h^2(1-h)^2/6$ more surplus. The difference vanishes only at zero or full
preference. Its largest value is $1/96$, uniquely at additive credit $1/2$ and
proportional preference $3/4$, when the first supplier wins seven eighths of awards.
The comparison values actual scores, not adjusted bid scores or payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
comparison context. The equal-frequency loss and its extremum are derived here. -/
theorem matched (h k : ℝ) (credit : h ∈ Set.Icc 0 1) :
    let A := readings true h; let B := readings false k; let gap := B.2 - A.2
    (A.1=B.1 ↔ k=2 * h - h ^ 2) ∧ (A.1=B.1 → k ∈ Set.Icc 0 1 ∧
      gap=h ^ 2 * (1 - h) ^ 2 / 6 ∧ 0≤gap ∧ (gap=0 ↔ h=0 ∨ h=1) ∧ gap≤1 / 96 ∧
      (gap=1 / 96 ↔ h=1 / 2 ∧ k=3 / 4 ∧ 1 / 2 + A.1=7 / 8)) := by
  intro A B gap
  have power (n : ℕ) (b : ℝ) : (∫ z in (0 : ℝ)..b, z ^ n)=b ^ (n + 1) / ((n : ℝ) + 1) := by
    rw [integral_pow]; simp
  have base : A=(h - h ^ 2 / 2, h ^ 2 / 2 - h ^ 3 / 3) := by
    dsimp [A, readings]; apply Prod.ext <;> dsimp only
    · rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id]; simp
    · have eq : (fun z : ℝ => z * (1 - z))=(fun z => z ^ 1 - z ^ 2) := by funext z; ring
      rw [eq, intervalIntegral.integral_sub (f := fun x : ℝ => x ^ 1) (g := fun x : ℝ => x ^ 2)
        ((continuous_id.pow 1).intervalIntegrable ..) ((continuous_id.pow 2).intervalIntegrable ..),
        power, power]; norm_num
  have other : B=(k / 2, k ^ 2 / 6) := by
    dsimp [B, readings]; apply Prod.ext <;> dsimp only
    · rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · have eq : (fun z : ℝ => (k * z) ^ 2 / 2)=(fun z => (k ^ 2 / 2) * z ^ 2) := by funext z; ring
      rw [eq, intervalIntegral.integral_const_mul, power]; ring
  have rule : A.1=B.1 ↔ k=2 * h - h ^ 2 := by
    rw [base, other]; constructor <;> intro e <;> linarith only [e]
  refine ⟨rule, ?_⟩; intro same; have price := rule.1 same
  have formula : gap=h ^ 2 * (1 - h) ^ 2 / 6 := by
    dsimp [gap]; rw [base, other]; dsimp; rw [price]; ring
  let t := h * (1 - h); have tn : 0≤t := mul_nonneg credit.1 (sub_nonneg.mpr credit.2)
  have bound : t≤1 / 4 := by dsimp [t]; nlinarith only [sq_nonneg (h - 1 / 2)]
  have val : gap=t ^ 2 / 6 := by rw [formula]; dsimp [t]; ring
  refine ⟨⟨by nlinarith only [price, credit.1, tn], by nlinarith only [price, sq_nonneg (1 - h)]⟩,
    formula, by rw [val]; positivity, ?_, ?_, ?_⟩
  · rw [val]; constructor
    · intro zero; have z : h * (1 - h)=0 := by change t=0; nlinarith only [zero, sq_nonneg t]
      rcases mul_eq_zero.mp z with l|r
      · exact Or.inl l
      · exact Or.inr (by linarith only [r])
    · rintro (rfl|rfl) <;> norm_num [t]
  · nlinarith only [val, mul_nonneg (sub_nonneg.mpr bound) (show 0≤1 / 4 + t by linarith)]
  · constructor
    · intro reached; have eq : t=1 / 4 := by
        by_contra no; nlinarith only [val, reached, mul_pos (sub_pos.mpr (lt_of_le_of_ne bound no))
          (show 0<1 / 4 + t by linarith)]
      dsimp [t] at eq; have mid : h=1 / 2 := by nlinarith only [eq, sq_nonneg (h - 1 / 2)]
      exact ⟨mid, by rw [mid] at price; linarith only [price], by rw [base, mid]; norm_num⟩
    · rintro ⟨rfl, _, _⟩; rw [formula]; norm_num

end MathlibExt.GameTheory.BidPreferenceLoss
