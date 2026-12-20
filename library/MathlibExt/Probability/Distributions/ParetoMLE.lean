/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ParetoTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Maximum likelihood for the continuous Pareto power law

Fix a lower cutoff `xmin > 0`. For an exponent `α > 1`, the continuous power law with cutoff
`xmin` is the Pareto law with scale `xmin` and shape `α - 1`: its density `p_α` is
`(α - 1) / xmin * (y / xmin) ^ (-α)` for `y ≥ xmin` and `0` below `xmin`, and it gives `[y, ∞)`
the mass `(y / xmin) ^ (-(α - 1))` for `y ≥ xmin`. For real data `x₁, …, xₙ`, this file defines
the log-likelihood `ℓ(α) = ∑ᵢ log p_α(xᵢ)` and studies it on `(1, ∞)`, with
`Sₙ = ∑ᵢ log (xᵢ / xmin)`.

## Main definitions

* `ProbabilityTheory.paretoLogLikelihood xmin x α`: the log-likelihood `∑ᵢ log p_α(xᵢ)`, with
  its unfolding `ProbabilityTheory.paretoLogLikelihood_def`.

## Main results

* `ProbabilityTheory.paretoLogLikelihood_maximum`: let `xmin > 0`, `n ≥ 1` and `xᵢ ≥ xmin` for
  every `i`. Then for `α > 1` the density and the tail of the Pareto law are as above and
  `ℓ(α) = n log (α - 1) - n log xmin - α Sₙ`; `Sₙ ≥ 0`, with `Sₙ > 0` exactly when some `xᵢ`
  exceeds `xmin` and `Sₙ = 0` exactly when every `xᵢ` equals `xmin`. If `Sₙ > 0`, then `ℓ` is
  strictly concave on `(1, ∞)` and `1 + n / Sₙ > 1` is its unique maximizer there. If `Sₙ = 0`,
  then `ℓ` is strictly increasing and not bounded above on `(1, ∞)`, and it has no maximum there.

## Implementation notes

* The density is Mathlib's `ProbabilityTheory.paretoPDFReal xmin (α - 1)` and the law is
  `ProbabilityTheory.paretoMeasure xmin (α - 1)`.
* The parts of the main result are stated separately by the undocumented lemmas
  `paretoPDFReal_sub_one_of_le`, `paretoMeasure_real_Ici`, `log_paretoPDFReal_sub_one`,
  `paretoLogLikelihood_eq`, `strictConcaveOn_paretoLogLikelihood`,
  `paretoLogLikelihood_lt_of_ne`, `strictMonoOn_paretoLogLikelihood` and
  `not_bddAbove_paretoLogLikelihood`, each with the hypotheses it needs.

## References

* [A. Clauset, C. R. Shalizi and M. E. J. Newman,
  *Power-law distributions in empirical data*][clauset2009powerlaw] (not read; unverified)
* [A. Clauset, C. R. Shalizi and M. E. J. Newman,
  *Power-law distributions in empirical data*, SIAM Rev. 51 (2009)][clauset2009powerlawsiam]
  (not read; unverified)
* [B. M. Hill,
  *A simple general approach to inference about the tail of a distribution*][hill1975simple]
  (not read; unverified)
* The ATLAS roadmap page *Continuous Pareto power-law maximum likelihood estimator*
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {n : ℕ} {xmin α y : ℝ} {x : Fin n → ℝ}

/-- **Pareto log-likelihood.** For a lower cutoff $x_{\min}$, real data points
$x_1, \dots, x_n$ and an exponent $\alpha$, the Pareto log-likelihood is
$\ell(\alpha) = \sum_{i=1}^n \log p_\alpha(x_i)$, where
$p_\alpha(y) = (\alpha - 1)\, x_{\min}^{\alpha - 1}\, y^{-\alpha}$ for $y \ge x_{\min}$ and
$p_\alpha(y) = 0$ for $y < x_{\min}$, the formula of the Pareto density with scale $x_{\min}$ and
shape $\alpha - 1$. The definition takes any real $x_{\min}$, $\alpha$ and $x_i$, data points
below $x_{\min}$ included. It reads $\log 0$ as $0$ and $\log u$ as
$\log |u|$ for $u < 0$, and real powers of non-positive numbers as $0^s = 0$ for $s \ne 0$,
$0^0 = 1$ and $u^s = |u|^s \cos(\pi s)$ for $u < 0$.

Source: introduced here, for the log-likelihood defined, for $n$ observations $x_i \ge x_{\min}$,
exponents $\alpha > 1$ and the density
$p_\alpha(y) = \frac{\alpha - 1}{x_{\min}} (y / x_{\min})^{-\alpha}$, in [A. Clauset,
C. R. Shalizi and M. E. J. Newman, *Power-law distributions in empirical data*
(§2, (2.2); App. B.1, (B.1)–(B.3))][clauset2009powerlaw] (not read; unverified). -/
noncomputable def paretoLogLikelihood (xmin : ℝ) (x : Fin n → ℝ) (α : ℝ) : ℝ :=
  ∑ i, log (paretoPDFReal xmin (α - 1) (x i))

-- Unfolds the Pareto log-likelihood, for any cutoff, data and exponent: `ℓ(α)` is the sum over the
-- data of the logarithm of the Pareto density with scale `xmin` and shape `α - 1`.
theorem paretoLogLikelihood_def (xmin : ℝ) (x : Fin n → ℝ) (α : ℝ) :
    paretoLogLikelihood xmin x α = ∑ i, log (paretoPDFReal xmin (α - 1) (x i)) := by
  simp only [paretoLogLikelihood]

-- For `y ≥ xmin > 0`, the Pareto density with shape `α - 1` is
-- `(α - 1) / xmin * (y / xmin) ^ (-α)`.
theorem paretoPDFReal_sub_one_of_le (hxmin : 0 < xmin) (hy : xmin ≤ y) (α : ℝ) :
    paretoPDFReal xmin (α - 1) y = (α - 1) / xmin * (y / xmin) ^ (-α) := by
  have hy0 : 0 < y := hxmin.trans_le hy
  have h1 : (0 : ℝ) < xmin ^ α := rpow_pos_of_pos hxmin α
  have h2 : (0 : ℝ) < y ^ α := rpow_pos_of_pos hy0 α
  rw [paretoPDFReal, ite_eq_left hy, show -(α - 1 + 1) = -α by ring, div_rpow hy0.le hxmin.le,
    rpow_neg hy0.le, rpow_neg hxmin.le, rpow_sub_one hxmin.ne']
  field_simp

-- The Pareto law with scale `xmin > 0` and shape `r > 0` gives `[y, ∞)` the mass
-- `(y / xmin) ^ (-r)` for `y ≥ xmin`.
theorem paretoMeasure_real_Ici (hxmin : 0 < xmin) {r : ℝ} (hr : 0 < r) (hy : xmin ≤ y) :
    (paretoMeasure xmin r).real (Ici y) = (y / xmin) ^ (-r) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ici y)] paretoPDFReal xmin r :=
    ae_of_all _ fun t => paretoPDFReal_nonneg hxmin.le hr.le t
  have hlin : ∫⁻ t in Ici y, paretoPDF xmin r t =
      ENNReal.ofReal (∫ t in Ici y, paretoPDFReal xmin r t) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_paretoPDFReal hxmin hr).integrableOn hnn).symm
  rw [measureReal_def, paretoMeasure, withDensity_apply _ measurableSet_Ici, hlin,
    integral_Ici_eq_integral_Ioi, integral_Ioi_paretoPDFReal hxmin hr hy,
    ENNReal.toReal_ofReal (rpow_nonneg (div_nonneg (hxmin.le.trans hy) hxmin.le) _)]

-- For `y ≥ xmin > 0` and `α > 1`, the log-density is
-- `log (α - 1) - log xmin - α * log (y / xmin)`.
theorem log_paretoPDFReal_sub_one (hxmin : 0 < xmin) (hy : xmin ≤ y) (hα : 1 < α) :
    log (paretoPDFReal xmin (α - 1) y) = log (α - 1) - log xmin - α * log (y / xmin) := by
  have hy0 : 0 < y := hxmin.trans_le hy
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  rw [paretoPDFReal_sub_one_of_le hxmin hy, log_mul (div_pos hα1 hxmin).ne'
    (rpow_pos_of_pos (div_pos hy0 hxmin) _).ne', log_div hα1.ne' hxmin.ne',
    log_rpow (div_pos hy0 hxmin)]
  ring

-- For data `x i ≥ xmin > 0` and `α > 1`, the log-likelihood is
-- `n log (α - 1) - n log xmin - α ∑ i, log (x i / xmin)`.
theorem paretoLogLikelihood_eq (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i) (hα : 1 < α) :
    paretoLogLikelihood xmin x α =
      n * log (α - 1) - n * log xmin - α * ∑ i, log (x i / xmin) := by
  simp only [paretoLogLikelihood, log_paretoPDFReal_sub_one hxmin (hx _) hα,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

-- For `n ≥ 1` data `x i ≥ xmin > 0`, the log-likelihood is strictly concave on `(1, ∞)`.
theorem strictConcaveOn_paretoLogLikelihood (hn : 0 < n) (hxmin : 0 < xmin)
    (hx : ∀ i, xmin ≤ x i) : StrictConcaveOn ℝ (Ioi 1) (paretoLogLikelihood xmin x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine StrictConcaveOn.congr ?_ fun α hα => (paretoLogLikelihood_eq hxmin hx hα).symm
  refine ⟨convex_Ioi 1, fun a ha b hb hab s t hs ht hst => ?_⟩
  have ha' : (0 : ℝ) < a - 1 := sub_pos.2 ha
  have hb' : (0 : ℝ) < b - 1 := sub_pos.2 hb
  have hlog := strictConcaveOn_log_Ioi.2 ha' hb' (fun h => hab (by linarith)) hs ht hst
  simp only [smul_eq_mul] at hlog ⊢
  have hlin : s * (a - 1) + t * (b - 1) = s * a + t * b - 1 := by linear_combination -hst
  rw [hlin] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hn'
  have hconst : s * (n * log xmin) + t * (n * log xmin) = n * log xmin := by
    rw [← add_mul, hst, one_mul]
  nlinarith [hmul, hconst]

-- For data `x i ≥ xmin > 0` with `S = ∑ i, log (x i / xmin) > 0`, every `α > 1` other than
-- `1 + n / S` has a smaller log-likelihood than `1 + n / S`.
theorem paretoLogLikelihood_lt_of_ne (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hS : 0 < ∑ i, log (x i / xmin)) (hα : 1 < α) (hne : α ≠ 1 + n / ∑ i, log (x i / xmin)) :
    paretoLogLikelihood xmin x α < paretoLogLikelihood xmin x (1 + n / ∑ i, log (x i / xmin)) := by
  set S := ∑ i, log (x i / xmin)
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [S] at hS
    · exact_mod_cast h
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hhat : 1 < 1 + n / S := lt_add_of_pos_right 1 (div_pos hn hS)
  rw [paretoLogLikelihood_eq hxmin hx hα, paretoLogLikelihood_eq hxmin hx hhat]
  -- with `t = (α - 1) S / n`, the difference of the two sides is `n (log t - (t - 1)) < 0`
  set t := (α - 1) * S / n with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≠ 1 := by
    intro h
    apply hne
    rw [htdef, div_eq_one_iff_eq hn.ne'] at h
    field_simp
    linarith
  have hkey : log (α - 1) - log (n / S) < t - 1 := by
    rw [← log_div hα1.ne' (div_pos hn hS).ne', show (α - 1) / (n / S) = t by
      rw [htdef]; field_simp]
    exact log_lt_sub_one_of_pos ht ht1
  have e1 : 1 + n / S - 1 = n / S := by ring
  have e2 : (1 + n / S) * S = S + n := by field_simp
  have e3 : n * (t - 1) = (α - 1) * S - n := by rw [htdef]; field_simp
  rw [e1, e2]
  nlinarith [mul_lt_mul_of_pos_left hkey hn, e3]

-- For `n ≥ 1` data `x i ≥ xmin > 0` with `∑ i, log (x i / xmin) = 0`, the log-likelihood is
-- strictly increasing on `(1, ∞)`.
theorem strictMonoOn_paretoLogLikelihood (hn : 0 < n) (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hS : ∑ i, log (x i / xmin) = 0) : StrictMonoOn (paretoLogLikelihood xmin x) (Ioi 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro a ha b hb hab
  rw [paretoLogLikelihood_eq hxmin hx ha, paretoLogLikelihood_eq hxmin hx hb, hS]
  have hlog := log_lt_log (sub_pos.2 (show (1 : ℝ) < a from ha)) (sub_lt_sub_right hab 1)
  nlinarith [mul_lt_mul_of_pos_left hlog hn']

-- For `n ≥ 1` data `x i ≥ xmin > 0` with `∑ i, log (x i / xmin) = 0`, the log-likelihood is
-- not bounded above on `(1, ∞)`.
theorem not_bddAbove_paretoLogLikelihood (hn : 0 < n) (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i)
    (hS : ∑ i, log (x i / xmin) = 0) : ¬BddAbove (paretoLogLikelihood xmin x '' Ioi 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rintro ⟨M, hM⟩
  set c := (M + n * log xmin) / n + 1 with hc
  have hα : (1 : ℝ) < 1 + exp c := lt_add_of_pos_right 1 (exp_pos c)
  have hle := hM ⟨1 + exp c, hα, rfl⟩
  rw [paretoLogLikelihood_eq hxmin hx hα, hS, add_sub_cancel_left, log_exp] at hle
  have : n * c = M + n * log xmin + n := by rw [hc]; field_simp
  nlinarith

/-- **Maximum likelihood for the Pareto exponent.** Fix a lower cutoff $x_{\min} > 0$ and
$n \ge 1$ real data points $x_1, \dots, x_n$ with $x_i \ge x_{\min}$ for every $i$. For an
exponent $\alpha > 1$, let $p_\alpha$ be the Pareto density with scale $x_{\min}$ and shape
$\alpha - 1$, given by $p_\alpha(y) = (\alpha - 1)\, x_{\min}^{\alpha - 1}\, y^{-\alpha}$ for
$y \ge x_{\min}$ and $p_\alpha(y) = 0$ for $y < x_{\min}$; let $P_\alpha$ be the measure on
$\mathbb{R}$ with density $p_\alpha$ with respect to Lebesgue measure; and let
$\ell(\alpha) = \sum_{i=1}^n \log p_\alpha(x_i)$ be the log-likelihood. Put
$S_n = \sum_{i=1}^n \log(x_i / x_{\min})$. Then:

- for every $\alpha > 1$, $P_\alpha$ is a probability measure, and for every $y \ge x_{\min}$,
  $p_\alpha(y) = \frac{\alpha - 1}{x_{\min}} (y / x_{\min})^{-\alpha}$ and
  $P_\alpha([y, \infty)) = (y / x_{\min})^{-(\alpha - 1)}$;
- for every $\alpha > 1$, $\ell(\alpha) = n \log(\alpha - 1) - n \log x_{\min} - \alpha S_n$;
- $S_n \ge 0$; $S_n > 0$ if and only if $x_i > x_{\min}$ for some $i$, that is,
  $\max_i x_i > x_{\min}$; and $S_n = 0$ if and only if $x_i = x_{\min}$ for every $i$;
- if $S_n > 0$, then $\ell$ is strictly concave on $(1, \infty)$, the number
  $\hat\alpha = 1 + n / S_n$ satisfies $\hat\alpha > 1$, and $\ell(\alpha) < \ell(\hat\alpha)$ for
  every $\alpha > 1$ with $\alpha \ne \hat\alpha$;
- if $S_n = 0$, then $\ell(\alpha) = n \log(\alpha - 1) - n \log x_{\min}$ for every
  $\alpha > 1$, $\ell$ is strictly increasing on $(1, \infty)$, it is not bounded above on
  $(1, \infty)$, and no $\alpha > 1$ maximizes $\ell$ on $(1, \infty)$.

Source: the ATLAS roadmap page *Continuous Pareto power-law maximum likelihood estimator*, whose
statement this follows; the page cites [B. M. Hill, *A simple general approach to inference
about the tail of a distribution* (Equation (7))][hill1975simple] (not read; unverified) and
[A. Clauset, C. R. Shalizi and M. E. J. Newman, *Power-law distributions in empirical data*,
SIAM Rev. 51 (2009) (§3.1, Equation (3.1))][clauset2009powerlawsiam] (not read; unverified). For
$\alpha > 1$, the normalized density (2.2), the tail $P_\alpha([y, \infty))$ (2.6), the
log-likelihood (B.3) of $n$ observations $x_i \ge x_{\min}$ and the maximum likelihood estimate
$\hat\alpha$ ((3.1), (B.4)) are given, with no proof that $\hat\alpha$ is the unique maximizer
of $\ell$ on $(1, \infty)$, in the preprint [A. Clauset, C. R. Shalizi and M. E. J. Newman,
*Power-law distributions in empirical data* (§2, (2.2) and (2.6); §3.1, (3.1); App. B.1,
(B.1)–(B.4))][clauset2009powerlaw] (not read; unverified). The proofs are derived here. -/
theorem paretoLogLikelihood_maximum (hn : 0 < n) (hxmin : 0 < xmin) (hx : ∀ i, xmin ≤ x i) :
    (∀ α, 1 < α → IsProbabilityMeasure (paretoMeasure xmin (α - 1)) ∧
      ∀ y, xmin ≤ y → paretoPDFReal xmin (α - 1) y = (α - 1) / xmin * (y / xmin) ^ (-α) ∧
        (paretoMeasure xmin (α - 1)).real (Ici y) = (y / xmin) ^ (-(α - 1))) ∧
    (∀ α, 1 < α → paretoLogLikelihood xmin x α =
      n * log (α - 1) - n * log xmin - α * ∑ i, log (x i / xmin)) ∧
    0 ≤ ∑ i, log (x i / xmin) ∧
    (0 < ∑ i, log (x i / xmin) ↔ ∃ i, xmin < x i) ∧
    (∑ i, log (x i / xmin) = 0 ↔ ∀ i, x i = xmin) ∧
    (0 < ∑ i, log (x i / xmin) →
      StrictConcaveOn ℝ (Ioi 1) (paretoLogLikelihood xmin x) ∧
        1 < 1 + n / ∑ i, log (x i / xmin) ∧
        ∀ α, 1 < α → α ≠ 1 + n / ∑ i, log (x i / xmin) →
          paretoLogLikelihood xmin x α <
            paretoLogLikelihood xmin x (1 + n / ∑ i, log (x i / xmin))) ∧
    (∑ i, log (x i / xmin) = 0 →
      (∀ α, 1 < α → paretoLogLikelihood xmin x α = n * log (α - 1) - n * log xmin) ∧
        StrictMonoOn (paretoLogLikelihood xmin x) (Ioi 1) ∧
        ¬BddAbove (paretoLogLikelihood xmin x '' Ioi 1) ∧
        ¬∃ α ∈ Ioi 1, IsMaxOn (paretoLogLikelihood xmin x) (Ioi 1) α) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- each term `log (x i / xmin)` is nonnegative, and zero exactly when `x i = xmin`
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ log (x i / xmin) :=
    fun i _ => log_nonneg ((one_le_div hxmin).2 (hx i))
  have hpos : ∀ i, 0 < log (x i / xmin) ↔ xmin < x i := fun i => by
    rw [log_pos_iff (div_pos (hxmin.trans_le (hx i)) hxmin).le, one_lt_div hxmin]
  have hzero : ∀ i, log (x i / xmin) = 0 ↔ x i = xmin := fun i => by
    rw [← (hterm i (Finset.mem_univ i)).ge_iff_eq', ← not_lt, hpos, not_lt]
    exact ⟨fun h => le_antisymm h (hx i), fun h => h.le⟩
  refine ⟨fun α hα => ⟨isProbabilityMeasure_paretoMeasure hxmin (sub_pos.2 hα),
      fun y hy => ⟨paretoPDFReal_sub_one_of_le hxmin hy α,
        paretoMeasure_real_Ici hxmin (sub_pos.2 hα) hy⟩⟩,
    fun α hα => paretoLogLikelihood_eq hxmin hx hα, Finset.sum_nonneg hterm, ?_, ?_,
    fun hS => ⟨strictConcaveOn_paretoLogLikelihood hn hxmin hx,
      lt_add_of_pos_right 1 (div_pos hn' hS),
      fun α hα hne => paretoLogLikelihood_lt_of_ne hxmin hx hS hα hne⟩,
    fun hS => ⟨fun α hα => by rw [paretoLogLikelihood_eq hxmin hx hα, hS, mul_zero, sub_zero],
      strictMonoOn_paretoLogLikelihood hn hxmin hx hS,
      not_bddAbove_paretoLogLikelihood hn hxmin hx hS, ?_⟩⟩
  · rw [Finset.sum_pos_iff_of_nonneg hterm]
    simp only [Finset.mem_univ, true_and, hpos]
  · rw [Finset.sum_eq_zero_iff_of_nonneg hterm]
    simp only [Finset.mem_univ, true_imp_iff, hzero]
  · rintro ⟨α, hα, hmax⟩
    exact not_bddAbove_paretoLogLikelihood hn hxmin hx hS
      ⟨paretoLogLikelihood xmin x α, by rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ⟩

end ProbabilityTheory
