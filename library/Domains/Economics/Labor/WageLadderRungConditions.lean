/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Labor.UrnBallHiringEmployment
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The rung conditions determine the wage ladder from the top

In Delacroix and Shi's model of directed search on the job, a ladder of $M$ wage rungs, with
queue lengths, values of employment and the value of unemployment, satisfies free entry of firms
on each rung, the value equations of employed workers, the rung conditions
$J_i - J_{i-1} = C/f_i$ and the value equation of the unemployed. This file shows that these
conditions determine the whole ladder recursively from its top rung.

## Main results

* `ladder_eq_of_rungConditions`: the hiring probabilities, queue lengths, applicant hiring
  probabilities, wages and values of employment rung by rung from the top, and the value of
  unemployment.

## References

* [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder* (Section 4,
  equations (15)–(19) for the rung conditions and (25)–(29) for the recursion, Proposition 1, and
  its proof in Appendix B)][delacroix2006directed] (not read; unverified)
-/

public section

namespace Domains.Economics.Labor.WageLadder

open Real Finset
open WantedExt.Economics.UrnBallHiringEmploymentWanted

/-- **The rung conditions determine the ladder from the top.** Let $M \ge 1$, $r > 0$,
$\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, $\lambda_0 \in (0, 1)$, a vacancy cost
$C > 0$, an application cost $S > 0$, output $y$ and unemployment income $b$, and let $h$, $q$ and
$f$ be the urn-ball hiring, applicant hiring and offer functions for $C$ and $S$. Consider wages
$w_1, \dots, w_M$, queue lengths $a_1, \dots, a_M > 0$ with $h_i = h(a_i)$, $q_i = q(a_i)$,
$f_i = f(a_i)$ and $q_{M+1} = 0$, values of employment $J_1, \dots, J_M$ and a value of
unemployment $J_0 = J_u$. Suppose that, for $i = 1, \dots, M$, free entry
$C/h_i = (y - w_i)/(r + \sigma + \lambda_1 q_{i+1})$ and the rung condition
$J_i - J_{i-1} = C/f_i$ hold, that the values of employment satisfy

$$J_i = \frac{w_i + \sigma J_u - \lambda_1 S + \lambda_1 q_{i+1} J_{i+1}}
  {r + \sigma + \lambda_1 q_{i+1}} \quad (i < M), \qquad
  J_M = \frac{w_M + \sigma J_u}{r + \sigma},$$

and that $r J_u = b - \lambda_0 S + \lambda_0 q_1 (J_1 - J_u)$. Then, for $j = 0, \dots, M - 1$,

$$h_{M-j} = \frac{(r + \sigma + \lambda_1 q_{M-j+1})\, C}{y - w_{M-j}}, \qquad
  a_{M-j} = -\ln(1 - h_{M-j}), \qquad q_{M-j} = \frac{h_{M-j}}{a_{M-j}},$$

for $j = 0, \dots, M - 2$,

$$w_{M-j-1} = w_M + \lambda_1 S - \frac{\lambda_1 q_{M-j} C}{f_{M-j}}
  - (r + \sigma)\, C \sum_{t=0}^{j} \frac{1}{f_{M-t}}, \qquad
  J_{M-j-1} = \frac{\sigma J_u + w_M}{r + \sigma} - C \sum_{t=0}^{j} \frac{1}{f_{M-t}},$$

and $J_u = \frac{1}{r} \bigl( b - \lambda_0 S + \lambda_0 C\, q_1 / f_1 \bigr)$.

The hypotheses $\sigma + \lambda_1 \le 1$ and $\lambda_0 \in (0, 1)$ are the page's; the proof does
not use them, since the recursion follows from the equations alone.

Source: as stated on the repository page *The rung conditions determine the ladder from the top*
(`the-rung-conditions-determine-the-ladder-from-the-top.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency`), which
credits [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder* (Section 4,
equations (15)–(19) for the rung conditions and (25)–(29) for the recursion, Proposition 1, and
its proof in Appendix B)][delacroix2006directed] (not read; unverified). -/
theorem ladder_eq_of_rungConditions {M : ℕ} (hM : 1 ≤ M) {r σ lam₁ lam₀ C S y b Ju : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (hlam₁ : 0 < lam₁) (_hσlam : σ + lam₁ ≤ 1)
    (_hlam₀ : lam₀ ∈ Set.Ioo 0 1) (hC : 0 < C) (hS : 0 < S)
    {w a J : ℕ → ℝ} :
    let U := (urnBallHiringEmployment C S hC hS).1
    let Q : ℕ → ℝ := fun i => if i ≤ M then U.applicantHireProb (a i) else 0
    (∀ i, 1 ≤ i → i ≤ M → 0 < a i) →
    (∀ i, 1 ≤ i → i ≤ M → C / U.hireProb (a i) = (y - w i) / (r + σ + lam₁ * Q (i + 1))) →
    (∀ i, 1 ≤ i → i < M → J i = (w i + σ * Ju - lam₁ * S + lam₁ * Q (i + 1) * J (i + 1)) /
      (r + σ + lam₁ * Q (i + 1))) →
    J M = (w M + σ * Ju) / (r + σ) →
    J 0 = Ju →
    (∀ i, 1 ≤ i → i ≤ M → J i - J (i - 1) = C / U.offerValue (a i)) →
    r * Ju = b - lam₀ * S + lam₀ * Q 1 * (J 1 - Ju) →
    (∀ j < M, U.hireProb (a (M - j)) =
        (r + σ + lam₁ * Q (M - j + 1)) * C / (y - w (M - j)) ∧
      a (M - j) = -Real.log (1 - U.hireProb (a (M - j))) ∧
      U.applicantHireProb (a (M - j)) = U.hireProb (a (M - j)) / a (M - j)) ∧
    (∀ j, j + 2 ≤ M →
      w (M - j - 1) = w M + lam₁ * S - lam₁ * Q (M - j) * C / U.offerValue (a (M - j)) -
        (r + σ) * C * ∑ t ∈ range (j + 1), 1 / U.offerValue (a (M - t)) ∧
      J (M - j - 1) = (σ * Ju + w M) / (r + σ) -
        C * ∑ t ∈ range (j + 1), 1 / U.offerValue (a (M - t))) ∧
    Ju = (b - lam₀ * S + lam₀ * C * (Q 1 / U.offerValue (a 1))) / r := by
  intro U Q ha hfree hval hJM hJ0 hrung hu
  obtain ⟨hh, hq, -, -, -⟩ := (urnBallHiringEmployment C S hC hS).2
  have hh_pos (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ M) : 0 < U.hireProb (a i) := by
    rw [hh _ (ha i h1 h2).le]
    linarith [Real.exp_lt_one_iff.2 (neg_neg_of_pos (ha i h1 h2))]
  have hQ (i : ℕ) (h1 : 1 ≤ i) : 0 ≤ Q i := by
    simp only [Q]
    split_ifs with h2
    · rw [hq _ (ha i h1 h2)]
      exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (ha i h1 h2).le)))
        (ha i h1 h2).le
    · exact le_rfl
  have hD (i : ℕ) : 0 < r + σ + lam₁ * Q (i + 1) := by
    have := mul_nonneg hlam₁.le (hQ (i + 1) (by omega))
    linarith
  -- Summing the rung conditions down from the top.
  have hJsum (j : ℕ) (hj : j + 1 ≤ M) :
      J (M - j - 1) = J M - C * ∑ t ∈ range (j + 1), 1 / U.offerValue (a (M - t)) := by
    induction j with
    | zero =>
      have := hrung M hM le_rfl
      simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, mul_one_div]
      linarith
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hrung (M - k - 1) (by omega) (by omega)
      rw [sum_range_succ, show M - (k + 1) = M - k - 1 by omega, mul_add, mul_one_div]
      linarith
  refine ⟨fun j hj => ⟨?_, ?_, ?_⟩, fun j hj => ⟨?_, ?_⟩, ?_⟩
  · have h1 : 1 ≤ M - j := by omega
    have h2 : M - j ≤ M := Nat.sub_le M j
    have hpos := hh_pos _ h1 h2
    have hDj := hD (M - j)
    have hfe := hfree _ h1 h2
    have hyw : 0 < y - w (M - j) := by
      have : 0 < C / U.hireProb (a (M - j)) := div_pos hC hpos
      rw [hfe] at this
      exact (div_pos_iff_of_pos_right hDj).1 this
    rw [div_eq_div_iff hpos.ne' hDj.ne'] at hfe
    rw [eq_div_iff hyw.ne']
    linarith
  · have h1 : 1 ≤ M - j := by omega
    rw [hh _ (ha _ h1 (Nat.sub_le M j)).le, sub_sub_cancel, Real.log_exp, neg_neg]
  · have h1 : 1 ≤ M - j := by omega
    rw [hq _ (ha _ h1 (Nat.sub_le M j)), hh _ (ha _ h1 (Nat.sub_le M j)).le]
  · have hi1 : 1 ≤ M - j - 1 := by omega
    have hiM : M - j - 1 < M := by omega
    have hv := hval _ hi1 hiM
    rw [show M - j - 1 + 1 = M - j by omega] at hv
    have hr' := hrung (M - j) (by omega) (Nat.sub_le M j)
    have hJ := hJsum j (by omega)
    rw [hJM] at hJ
    have hDj := hD (M - j - 1)
    rw [show M - j - 1 + 1 = M - j by omega] at hDj
    rw [eq_div_iff hDj.ne'] at hv
    have hrs : (r + σ) ≠ 0 := by linarith
    have : J (M - j - 1) * (r + σ) = σ * Ju + w M -
        (r + σ) * C * ∑ t ∈ range (j + 1), 1 / U.offerValue (a (M - t)) := by
      rw [hJ]; field_simp; ring
    have hJi : J (M - j) = J (M - j - 1) + C / U.offerValue (a (M - j)) := by linarith
    rw [hJi] at hv
    linear_combination -hv + this
  · have hJ := hJsum j (by omega)
    rw [hJ, hJM, add_comm (w M)]
  · have h1 := hrung 1 le_rfl hM
    rw [show (1 : ℕ) - 1 = 0 from rfl, hJ0] at h1
    rw [h1] at hu
    rw [eq_div_iff hr.ne']
    linear_combination hu

end Domains.Economics.Labor.WageLadder
