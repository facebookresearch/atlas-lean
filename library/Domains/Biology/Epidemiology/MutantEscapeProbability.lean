/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination

/-!
# Escape probability of a rare resistant mutant and mutation-rate shift invariance

Fix a configuration `c` of a vaccination campaign over the time interval `[0, T]`: a vaccination
regime and all model parameters except the probability `μ` that an infection produces a
vaccine-resistant mutant. Let `x t` be the stream of new infections at time `t` and `p t` the
probability that a resistant mutant arising at time `t` takes over, assuming that no other mutant
arises; neither depends on `μ`. Treating mutant arrivals as independent, the probability that at
least one mutant arises and takes over is the geometric (product) integral

`P(c, μ) = 1 - ∏_{t=0}^{T} (1 - p t) ^ (μ x t dt)`.

For `x ≥ 0` and `0 ≤ p t < 1` on `[0, T]`, with `t ↦ x t * log (1 - p t)` integrable, this is
`1 - exp (∫ t in 0..T, μ * x t * log (1 - p t))` (`escapeProb`). The definition accepts any real
functions, with Lean's conventions `log 0 = 0` and `log y = log |y|`, and with the interval
integral of a non-integrable function equal to `0`; where `p t = 1` and `μ * x t ≠ 0` on a set of
positive measure, it differs from the product integral. With the escape exponent
`A(c) = -∫ t in 0..T, x t * log (1 - p t)` (`escapeExponent`), it is
`P(c, μ) = 1 - exp (-(μ A(c)))`.

## Main definitions

* `escapeExponent T x p`: the exponent `A(c)`.
* `escapeProb T x p μ`: the escape probability `P(c, μ)`.

## Main result

* `escapeProb_shift_invariance`: `log (1 - P(c, μ)) = μ ∫ x log (1 - p)` and
  `P(c, μ) = 1 - exp (-(μ A(c)))`; `A(c) ≥ 0` when `T ≥ 0`, `x ≥ 0` and `0 ≤ p < 1` on
  `[0, T]`; if `P(c₁, μ₁) = P(c₂, μ₂)` then `P(c₁, α μ₁) = P(c₂, α μ₂)` for every `α`; and if
  `A(c₁), A(c₂) > 0` then `P(c₁, μ) = P(c₂, μ A(c₁) / A(c₂))` for every `μ`, so that the
  curves `s ↦ P(cᵢ, 10 ^ s)` of escape probability against `log₁₀ μ` are horizontal translates
  of each other by `log₁₀ (A(c₁) / A(c₂))`.

## References

* X. Zhang, G. Lobinska, M. Feldman, E. Dekel, M. A. Nowak, Y. Pilpel, Y. Pauzner, B. Barzel
  and A. Pauzner, *A spatial vaccination strategy to reduce the risk of vaccine-resistant
  variants*, PLoS Computational Biology 18 (2022) e1010391, Section 2A ("A measure for
  differences in escape risk": the escape probability, the logarithmic identity in the proof of
  the Claim, the Claim, and the lateral shifts of the curves of Figure 4),
  https://doi.org/10.1371/journal.pcbi.1010391. The exponent `A(c)`, its sign, the form
  `1 - exp (-(μ A(c)))` and the explicit factor and shift between the curves are derived here.
-/

@[expose] public section

open Real

namespace Domains.Biology.Epidemiology.MutantEscapeProbability

/-- **Escape exponent of a configuration.** For a campaign over `[0, T]` with stream of new
infections `x t` and probability `p t` that a resistant mutant arising at time `t` takes over,
`A = -∫ t in 0..T, x t * log (1 - p t)`, so that `escapeProb T x p μ = 1 - exp (-(μ A))`.
The definition accepts any real functions, with Lean's conventions `log 0 = 0` and
`log y = log |y|`, and with the interval integral of a non-integrable function equal to `0`.

Source: X. Zhang, G. Lobinska, M. Feldman, E. Dekel, M. A. Nowak, Y. Pilpel, Y. Pauzner,
B. Barzel and A. Pauzner, PLoS Computational Biology 18 (2022) e1010391, Section 2A: the
integral appears in the proof of the Claim; the name `A` and its sign are derived here. -/
noncomputable def escapeExponent (T : ℝ) (x p : ℝ → ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..T, x t * log (1 - p t)

/-- **Escape probability of a rare resistant mutant.** For a campaign over `[0, T]` with stream
of new infections `x t`, probability `p t` that a resistant mutant arising at time `t` takes over
(assuming no other mutant arises) and probability `μ` that an infection produces a resistant
mutant, the probability that at least one mutant arises and takes over is the geometric
(product) integral `1 - ∏_{t=0}^{T} (1 - p t) ^ (μ x t dt)`. This definition is
`1 - exp (∫ t in 0..T, μ * x t * log (1 - p t))`. For `x ≥ 0` and `0 ≤ p t < 1` on `[0, T]`,
with `t ↦ x t * log (1 - p t)` integrable, it is the geometric integral. The definition accepts
any real functions, with Lean's conventions `log 0 = 0` and `log y = log |y|`, and with the
interval integral of a non-integrable function equal to `0`; where `p t = 1` and `μ * x t ≠ 0` on a
set of positive measure, it differs from the product integral (with `x = p = 1` on `[0, 1]` and
`μ = 1` it is `0`, while the escape probability is `1`).

Source: X. Zhang, G. Lobinska, M. Feldman, E. Dekel, M. A. Nowak, Y. Pilpel, Y. Pauzner,
B. Barzel and A. Pauzner, PLoS Computational Biology 18 (2022) e1010391, Section 2A, the
probability of escape `P(c, μ)`. -/
noncomputable def escapeProb (T : ℝ) (x p : ℝ → ℝ) (μ : ℝ) : ℝ :=
  1 - exp (∫ t in (0 : ℝ)..T, μ * x t * log (1 - p t))

lemma log_one_sub_escapeProb (T : ℝ) (x p : ℝ → ℝ) (μ : ℝ) :
    log (1 - escapeProb T x p μ) = μ * ∫ t in (0 : ℝ)..T, x t * log (1 - p t) := by
  simp only [escapeProb, sub_sub_cancel, log_exp, mul_assoc, intervalIntegral.integral_const_mul]

lemma escapeProb_eq (T : ℝ) (x p : ℝ → ℝ) (μ : ℝ) :
    escapeProb T x p μ = 1 - exp (-(μ * escapeExponent T x p)) := by
  simp only [escapeProb, escapeExponent, mul_assoc, intervalIntegral.integral_const_mul, mul_neg,
    neg_neg]

/-- **Escape probability and mutation-rate shift invariance (Zhang et al.).** For a campaign
over `[0, T]`, let `x₁, p₁` and `x₂, p₂` be the infection streams and takeover probabilities of
two configurations `c₁, c₂`, and write `P(cᵢ, μ) = 1 - exp (∫ t in 0..T, μ xᵢ(t) log (1 - pᵢ(t)))`
(`escapeProb`) and `A(cᵢ) = -∫ t in 0..T, xᵢ(t) log (1 - pᵢ(t))` (`escapeExponent`). For
`xᵢ ≥ 0` and `0 ≤ pᵢ(t) < 1` on `[0, T]`, with `t ↦ xᵢ(t) log (1 - pᵢ(t))` integrable,
`P(cᵢ, μ)` is the escape probability, the geometric integral
`1 - ∏_{t=0}^{T} (1 - pᵢ(t)) ^ (μ xᵢ(t) dt)`; the statements below hold for any real functions,
with Lean's conventions `log 0 = 0` and `log y = log |y|`, and with the interval integral of a
non-integrable function equal to `0`. Then:

* `log (1 - P(c₁, μ)) = μ ∫ t in 0..T, x₁(t) log (1 - p₁(t))` for every real `μ` (the source's
  first step), and `P(c₁, μ) = 1 - exp (-(μ A(c₁)))` (derived here);
* if `T ≥ 0` and `x₁(t) ≥ 0` and `0 ≤ p₁(t) < 1` for every `t ∈ [0, T]`, then `A(c₁) ≥ 0`
  (derived here);
* (shift invariance, the source's Claim) if `P(c₁, μ₁) = P(c₂, μ₂)`, then
  `P(c₁, α μ₁) = P(c₂, α μ₂)` for every real `α`;
* if `A(c₁) > 0` and `A(c₂) > 0`, then `P(c₁, μ) = P(c₂, μ A(c₁) / A(c₂))` for every real `μ`,
  and `P(c₁, 10 ^ s) = P(c₂, 10 ^ (s + log₁₀ (A(c₁) / A(c₂))))` for every real `s`: plotted
  against `log₁₀ μ`, the escape-probability curves of the two configurations are horizontal
  translates of each other by `log₁₀ (A(c₁) / A(c₂))`. The source states that the curves are
  lateral shifts of one another; the factor and the shift are derived here.

Source: X. Zhang, G. Lobinska, M. Feldman, E. Dekel, M. A. Nowak, Y. Pilpel, Y. Pauzner,
B. Barzel and A. Pauzner, *A spatial vaccination strategy to reduce the risk of
vaccine-resistant variants*, PLoS Computational Biology 18 (2022) e1010391, Section 2A
("A measure for differences in escape risk": the escape probability, the Claim and its proof,
and the lateral shifts of the curves of Figure 4). -/
theorem escapeProb_shift_invariance (T : ℝ) (x₁ p₁ x₂ p₂ : ℝ → ℝ) :
    (∀ μ : ℝ, log (1 - escapeProb T x₁ p₁ μ) = μ * ∫ t in (0 : ℝ)..T, x₁ t * log (1 - p₁ t)) ∧
    (∀ μ : ℝ, escapeProb T x₁ p₁ μ = 1 - exp (-(μ * escapeExponent T x₁ p₁))) ∧
    (0 ≤ T → (∀ t ∈ Set.Icc 0 T, 0 ≤ x₁ t ∧ 0 ≤ p₁ t ∧ p₁ t < 1) →
      0 ≤ escapeExponent T x₁ p₁) ∧
    (∀ μ₁ μ₂ α : ℝ, escapeProb T x₁ p₁ μ₁ = escapeProb T x₂ p₂ μ₂ →
      escapeProb T x₁ p₁ (α * μ₁) = escapeProb T x₂ p₂ (α * μ₂)) ∧
    (0 < escapeExponent T x₁ p₁ → 0 < escapeExponent T x₂ p₂ →
      (∀ μ : ℝ, escapeProb T x₁ p₁ μ =
        escapeProb T x₂ p₂ (μ * escapeExponent T x₁ p₁ / escapeExponent T x₂ p₂)) ∧
      ∀ s : ℝ, escapeProb T x₁ p₁ ((10 : ℝ) ^ s) =
        escapeProb T x₂ p₂ ((10 : ℝ) ^ (s + logb 10
          (escapeExponent T x₁ p₁ / escapeExponent T x₂ p₂)))) := by
  have hratio : ∀ μ : ℝ, escapeExponent T x₂ p₂ ≠ 0 → escapeProb T x₁ p₁ μ =
      escapeProb T x₂ p₂ (μ * escapeExponent T x₁ p₁ / escapeExponent T x₂ p₂) := by
    intro μ h₂
    rw [escapeProb_eq, escapeProb_eq, div_mul_cancel₀ _ h₂]
  refine ⟨log_one_sub_escapeProb T x₁ p₁, escapeProb_eq T x₁ p₁, ?_, ?_, ?_⟩
  · intro hT hxp
    rw [escapeExponent, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hT fun t ht => ?_
    obtain ⟨hx, hp0, hp1⟩ := hxp t ht
    rw [← mul_neg]
    exact mul_nonneg hx (neg_nonneg.2 (log_nonpos (by linarith) (by linarith)))
  · intro μ₁ μ₂ α h
    rw [escapeProb_eq, escapeProb_eq, sub_right_inj, exp_eq_exp] at h
    rw [escapeProb_eq, escapeProb_eq, sub_right_inj, exp_eq_exp]
    linear_combination α * h
  · intro h₁ h₂
    refine ⟨fun μ => hratio μ h₂.ne', fun s => ?_⟩
    rw [rpow_add (by norm_num : (0 : ℝ) < 10),
      rpow_logb (by norm_num) (by norm_num) (div_pos h₁ h₂), ← mul_div_assoc]
    exact hratio _ h₂.ne'

end Domains.Biology.Epidemiology.MutantEscapeProbability
