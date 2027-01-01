/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.TokenLevelKL
public import CSLibExt.ComputerScience.StochasticRounding
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import MathlibExt.InformationTheory.PinskerPMF
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.BoundedTiltVariationEnvelope
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.PACBayes
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# A language model with rounded logits

A language model gives, after every beginning of a text, a score, the logit, to every token of a
finite vocabulary, and draws the next token from the softmax of these scores. Run in low precision,
the model uses scores with small errors. After $T$ tokens, how far is the law of its texts from the
law of the exact model, and does rounding at random help?

Let $V$ be a finite nonempty vocabulary. After every beginning $h$ of a text, the exact model has
the logits $z_h \in \mathbb{R}^V$ and draws the next token from the softmax law
$p_h(a) = e^{z_h(a)}/\sum_b e^{z_h(b)}$; $P$ is the law of the first $T$ tokens. A model with the
logits $z_h + e_h$, with errors $e_h$ that are the same at every visit of $h$, has the law $Q$. If
instead the logits used after $h$ are random, with a law $\rho_h$ of mean $z_h$, the next token has
the law $\bar p_h(a) = \mathbb{E}[e^{r(a)}/\sum_b e^{r(b)}]$ for $r$ drawn from $\rho_h$, and $R$ is
the law of the first $T$ tokens drawn from the laws $\bar p_h$. The distances are the
Kullback–Leibler divergence $\mathrm{KL}$ in nats and the total variation $\mathrm{TV}$, half the
sum of the absolute differences of the probabilities.

* `softmaxPMF`: the softmax law of logits.
* `averagedPMF`: the mean $\bar p$ of the softmax law of random logits.
* `logit_errors_one_token`: for logits $z$ and errors $e$ with $e(a) - e(b) \le D$ for all tokens,
  every ratio of the probabilities of the two softmax laws lies in $[e^{-D}, e^{D}]$, both
  divergences are at most $D^2/8$ and the total variation is at most $\tanh(D/4)$.
* `logit_errors_many_tokens`: for errors at most $\varepsilon$ in absolute value after every
  beginning, both divergences between $P$ and $Q$ are at most $T\varepsilon^2/2$ and
  $\mathrm{TV}(P, Q) \le \varepsilon\sqrt T/2$.
* `fair_coins_against_shifted_logits`: for every real $\varepsilon$, $T$ tosses of a fair coin
  against $T$ tosses of the coin with the logits $\varepsilon$ and $-\varepsilon$, which comes up
  heads with probability $1/2 + q$ with $q = \tanh(\varepsilon)/2$, are at total variation at least
  $1 - e^{-Tq^2/2}$.
* `mean_zero_errors_one_token`: for random logits $r$ with mean $z$ and
  $|r(a) - z(a)| \le \varepsilon$ for every token almost surely, under any joint law,
  $e^{-\varepsilon^2/2} \le \bar p(a)/p(a) \le e^{2\varepsilon^2}$ and both divergences between $p$
  and $\bar p$ are at most $25\varepsilon^4/32$.
* `fresh_mean_zero_errors_many_tokens`: with such random logits after every beginning, both
  divergences between $P$ and $R$ are at most $25T\varepsilon^4/32$ and
  $\mathrm{TV}(P, R) \le (5/8)\varepsilon^2\sqrt T$.
* `rounding_to_a_grid`: for a grid of step $g > 0$, rounding every logit to a nearest point gives
  the bounds $Tg^2/8$ and $g\sqrt T/4$, and rounding at random to one of the two nearest points with
  mean the logit gives the bounds $25Tg^4/32$ and $(5/8)g^2\sqrt T$. The coefficient of $T$ in the
  divergence bound is smaller for rounding at random exactly when $g < 2/5$. For $T \ge 1$, the
  total variation bound is smaller exactly when $g < 2/5$.

**Reading.** For a model whose logits have errors at most $\varepsilon$, the same at every visit of
a beginning, the law of the first $T$ tokens is within $\varepsilon\sqrt T/2$ of the exact law in
total variation; for $\varepsilon > 0$ the bound says something only when $T < 4/\varepsilon^2$,
since a total variation is at most $1$. For every real $\varepsilon$, $T$ tosses of a fair coin and
$T$ tosses of the coin with the logits $\varepsilon$ and $-\varepsilon$ are at total variation at
least $1 - e^{-T\tanh(\varepsilon)^2/8}$, so for $\varepsilon \ne 0$, errors at most $|\varepsilon|$
keep the total variation at most $1/10$ for $T \le 1/(25\varepsilon^2)$ tokens, and this coin shows
that they can make it at least $1/2$ for $T \ge 8 \log 2/\tanh(\varepsilon)^2$ tokens. When every
next-token law is the mean of laws with random logits, of mean the exact logits and with errors at
most $\varepsilon$, which models logits drawn afresh after every token, the total variation is at
most $(5/8)\varepsilon^2\sqrt T$, which for $\varepsilon \ne 0$ says something when $T <
64/(25\varepsilon^4)$. With $\varepsilon = 1/20$, the first bound gives a total variation at most
$1/10$ for $T \le 16$ tokens and the second for $T \le 4096$ tokens. For a grid of step $g > 0$ and
$T \ge 1$, the bounds for rounding at random are smaller than those for rounding to a nearest point
exactly when $g < 2/5$; this compares two upper bounds, not the distances themselves.

**Not claimed:** errors inside the network that change the later logits in another way than through
the text, sampling with a temperature or with truncation, and the quality of the texts.

## References

* Dwork and Roth, *The Algorithmic Foundations of Differential Privacy*, 2014 (not read;
  unverified).
* Tsybakov, *Introduction to Nonparametric Estimation* (2009), Section 2.3 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Real
open scoped ENNReal
open MathlibExt.Probability.MarkovMixing (tvDist)
open Cslib.MachineLearning.TokenLevelKL (seqLaw)

namespace Cslib.MachineLearning.LanguageModels.RoundedLogits

variable {V : Type*} [Fintype V] [Nonempty V]

-- A softmax coordinate is at most `1`.
private theorem softmax_le_one (z : V → ℝ) (a : V) : softmax z a ≤ 1 :=
  (single_le_sum (fun b _ => (softmax_pos z b).le) (mem_univ a)).trans_eq (sum_softmax z)

-- A softmax coordinate is a continuous function of the logits.
private theorem continuous_softmax_apply (a : V) : Continuous fun r : V → ℝ => softmax r a := by
  unfold softmax
  exact (continuous_exp.comp (continuous_apply a)).div
    (continuous_finsetSum _ fun b _ => continuous_exp.comp (continuous_apply b))
    fun r => (sum_exp_pos r).ne'

-- Under a probability law of the logits, a softmax coordinate is integrable.
private theorem integrable_softmax_apply (ρ : ProbabilityMeasure (V → ℝ)) (a : V) :
    Integrable (fun r => softmax r a) (ρ : Measure (V → ℝ)) :=
  Integrable.of_mem_Icc 0 1 (continuous_softmax_apply a).aemeasurable
    (ae_of_all _ fun r => ⟨(softmax_pos r a).le, softmax_le_one r a⟩)

/-- **The softmax law of logits.** For a finite nonempty set $V$ of tokens and logits
$z \in \mathbb{R}^V$, the softmax law gives the token $a$ the probability
$e^{z(a)}/\sum_{b \in V} e^{z(b)}$. Source: introduced here. -/
noncomputable def softmaxPMF (z : V → ℝ) : PMF V :=
  PMF.ofFintype (fun a => ENNReal.ofReal (softmax z a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (softmax_pos z a).le, sum_softmax,
      ENNReal.ofReal_one])

/-- **The law of the next token for random logits.** For a finite nonempty set $V$ of tokens and a
probability law $\rho$ of logits $r \in \mathbb{R}^V$, the averaged law gives the token $a$ the
probability $\mathbb{E}[e^{r(a)}/\sum_{b \in V} e^{r(b)}]$, the mean under $\rho$ of the softmax
probability of $a$. Source: introduced here. -/
noncomputable def averagedPMF (ρ : ProbabilityMeasure (V → ℝ)) : PMF V :=
  PMF.ofFintype (fun a => ENNReal.ofReal (∫ r, softmax r a ∂(ρ : Measure (V → ℝ)))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun r => (softmax_pos r a).le,
      ← integral_finsetSum _ fun a _ => integrable_softmax_apply ρ a]
    simp only [sum_softmax, integral_const, probReal_univ, smul_eq_mul, mul_one,
      ENNReal.ofReal_one])

-- The masses of a softmax law are the softmax coordinates.
private theorem toReal_softmaxPMF (z : V → ℝ) (a : V) :
    (softmaxPMF z a).toReal = softmax z a := by
  rw [softmaxPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (softmax_pos z a).le]

-- A softmax law charges every token.
private theorem softmaxPMF_ne_zero (z : V → ℝ) (a : V) : softmaxPMF z a ≠ 0 := by
  rw [softmaxPMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact softmax_pos z a

-- The masses of the averaged law are the means of the softmax coordinates.
private theorem toReal_averagedPMF (ρ : ProbabilityMeasure (V → ℝ)) (a : V) :
    (averagedPMF ρ a).toReal = ∫ r, softmax r a ∂(ρ : Measure (V → ℝ)) := by
  rw [averagedPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (integral_nonneg fun r => (softmax_pos r a).le)]

-- The real masses of a law on a finite type sum to `1`.
private theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h, ENNReal.toReal_one]

-- The softmax of `z + e` is the softmax of `z` reweighted by `exp e` and normalized.
private theorem softmax_add_eq (z e : V → ℝ) (a : V) :
    softmax (z + e) a = softmax z a * exp (e a) / ∑ b, softmax z b * exp (e b) := by
  have hS := (sum_exp_pos z).ne'
  simp only [softmax, Pi.add_apply, exp_add, div_mul_eq_mul_div, ← sum_div]
  rw [div_div_div_cancel_right₀ hS]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

-- Hoeffding's lemma for a law on a finite type, in the form of the library: if
-- `X a - X b ≤ D` for all tokens, then `∑ μ(a) exp (t X a) ≤ exp (t ∑ μ X + t² D² / 8)`.
private theorem sum_mul_exp_le (μ : PMF V) (X : V → ℝ) {D : ℝ} (hX : ∀ a b, X a - X b ≤ D)
    (t : ℝ) :
    ∑ a, (μ a).toReal * exp (t * X a) ≤
      exp (t * ∑ a, (μ a).toReal * X a + D ^ 2 * t ^ 2 / 8) := by
  obtain ⟨b0, -, hb0⟩ := exists_mem_eq_inf' univ_nonempty X
  have hg : ∀ a, X a - X b0 ∈ Set.Icc 0 D := fun a =>
    ⟨by rw [← hb0]; exact sub_nonneg.2 (inf'_le _ (mem_univ a)), hX a b0⟩
  have h := MathlibExt.Probability.PACBayes.integral_exp_mul_sub_le μ.toMeasure
    Measurable.of_discrete hg (-t)
  simp only [PMF.integral_eq_sum, smul_eq_mul] at h
  have hμ := sum_toReal_pmf μ
  have hmean : ∑ a, (μ a).toReal * (X a - X b0) = ∑ a, (μ a).toReal * X a - X b0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ, one_mul]
  rw [hmean] at h
  have hrw : ∀ a, exp (-t * (∑ a, (μ a).toReal * X a - X b0 - (X a - X b0))) =
      exp (-(t * ∑ a, (μ a).toReal * X a)) * exp (t * X a) := fun a => by
    rw [← exp_add]
    ring_nf
  simp only [hrw, mul_left_comm _ (exp (-(t * _))), ← mul_sum] at h
  rw [neg_sq] at h
  calc ∑ a, (μ a).toReal * exp (t * X a)
      = exp (t * ∑ a, (μ a).toReal * X a) *
          (exp (-(t * ∑ a, (μ a).toReal * X a)) * ∑ a, (μ a).toReal * exp (t * X a)) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (t * ∑ a, (μ a).toReal * X a) * exp (D ^ 2 * t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by rw [← exp_add]

-- A divergence of two laws on a finite type, the second charging every point, is at most
-- `ofReal c` when its real value is at most `c`.
private theorem klDiv_le_ofReal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hq : ∀ a, q a ≠ 0) {c : ℝ}
    (h : ∑ a, (p a).toReal * log ((p a).toReal / (q a).toReal) ≤ c) :
    klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal c := by
  have hpq : ∀ a, q a = 0 → p a = 0 := fun a h0 => absurd h0 (hq a)
  have hne : klDiv p.toMeasure q.toMeasure ≠ ∞ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hpq) Integrable.of_finite
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal ((toReal_klDiv_toMeasure hpq).trans_le h)

-- If every next-token divergence is at most `ofReal c`, the divergence of the laws of `T`
-- tokens is at most `ofReal (T c)`, by the chain rule of the library.
omit [Fintype V] [Nonempty V] in
private theorem klDiv_seqLaw_le [Finite V] {κ κ' : (t : ℕ) → (Fin t → V) → PMF V}
    (hκ' : ∀ t h a, κ' t h a ≠ 0) {c : ℝ}
    (hkl : ∀ t h, klDiv (κ t h).toMeasure (κ' t h).toMeasure ≤ ENNReal.ofReal c) (T : ℕ) :
    klDiv (seqLaw κ T).toMeasure (seqLaw κ' T).toMeasure ≤ ENNReal.ofReal (T * c) := by
  have := Fintype.ofFinite V
  rw [Cslib.MachineLearning.TokenLevelKL.klDiv_seqLaw_eq_sum
    (fun t h a h0 => absurd h0 (hκ' t h a))]
  calc ∑ t ∈ range T, ∑ h : Fin t → V,
        seqLaw κ t h * klDiv (κ t h).toMeasure (κ' t h).toMeasure
      ≤ ∑ t ∈ range T, ∑ h : Fin t → V, seqLaw κ t h * ENNReal.ofReal c :=
        sum_le_sum fun t _ => sum_le_sum fun h _ => by gcongr; exact hkl t h
    _ = ∑ t ∈ range T, ENNReal.ofReal c := by
        refine sum_congr rfl fun t _ => ?_
        have h1 := (seqLaw κ t).tsum_coe
        rw [tsum_fintype] at h1
        rw [← sum_mul, h1, one_mul]
    _ = ENNReal.ofReal (T * c) := by
        rcases le_total 0 c with hc | hc
        · rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        · rw [ENNReal.ofReal_of_nonpos hc, sum_const_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc)]

-- Pinsker's inequality of the library, in the form used here: if `KL(P ‖ Q) ≤ ofReal c`, the
-- total variation is at most `√(c / 2)`.
private theorem tvDist_le_of_klDiv_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} {c : ℝ} (hc : 0 ≤ c)
    (h : klDiv p.toMeasure q.toMeasure ≤ ENNReal.ofReal c) :
    tvDist (fun a => (p a).toReal) (fun a => (q a).toReal) ≤ √(c / 2) := by
  have h2 : ENNReal.ofReal ((∑ a, |(p a).toReal - (q a).toReal|) ^ 2) ≤
      ENNReal.ofReal (2 * c) := by
    calc _ ≤ 2 * klDiv p.toMeasure q.toMeasure := InformationTheory.pinsker_pmf p q
      _ ≤ 2 * ENNReal.ofReal c := by gcongr
      _ = ENNReal.ofReal (2 * c) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [div_pow]
  linarith

/-- **For logits $z$ and errors $e$ on a finite nonempty set of tokens with $e(a) - e(b) \le D$ for
all tokens $a$ and $b$, every ratio of the softmax probabilities of $z + e$ and of $z$ lies between
$e^{-D}$ and $e^D$, both Kullback–Leibler divergences between the two softmax laws are at most
$D^2/8$, and their total variation is at most $\tanh(D/4)$.** Let $V$ be a finite nonempty set of
tokens, $z, e \in \mathbb{R}^V$ and $D$ a real number with $e(a) - e(b) \le D$ for all $a, b \in V$,
so that $D \ge 0$. Let $p$ and $q$ be the softmax laws of $z$ and of $z + e$, with
$p(a) = e^{z(a)}/\sum_b e^{z(b)}$; let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_x \mu(x) \log (\mu(x)/\nu(x))$ be the Kullback–Leibler
divergence in nats and $\mathrm{TV}(\mu, \nu) = \frac12 \sum_x |\mu(x) - \nu(x)|$ the total
variation. Then:

1. $e^{-D} p(a) \le q(a) \le e^{D} p(a)$ for every token $a$;
2. $\mathrm{KL}(p \,\|\, q) \le D^2/8$;
3. $\mathrm{KL}(q \,\|\, p) \le D^2/8$;
4. $\mathrm{TV}(p, q) \le \tanh(D/4)$.

Source: derived here, except that for $D > 0$ item 1 is a case of the pointwise bound of the
exponential mechanism with the scores $z$ and $z + e - c$, where $c = (\min_a e(a) + \max_a
e(a))/2$, sensitivity bound $D/2$ and privacy parameter $D$: (Dwork and Roth, *The Algorithmic
Foundations of Differential Privacy*, 2014, the pointwise bound in the proof of Theorem 3.10) (not
read; unverified). Item 4 applies the total variation bound for reweighting a law by bounded
positive weights to the weights $e^{e(a)}$. -/
theorem logit_errors_one_token (z e : V → ℝ) {D : ℝ} (hD : ∀ a b, e a - e b ≤ D) :
    (∀ a, exp (-D) * softmax z a ≤ softmax (z + e) a ∧
      softmax (z + e) a ≤ exp D * softmax z a) ∧
    klDiv (softmaxPMF z).toMeasure (softmaxPMF (z + e)).toMeasure ≤
      ENNReal.ofReal (D ^ 2 / 8) ∧
    klDiv (softmaxPMF (z + e)).toMeasure (softmaxPMF z).toMeasure ≤
      ENNReal.ofReal (D ^ 2 / 8) ∧
    tvDist (softmax z) (softmax (z + e)) ≤ tanh (D / 4) := by
  have hp := softmax_pos z
  have hp1 := sum_softmax z
  set S := ∑ b, softmax z b * exp (e b) with hS_def
  have hq : ∀ a, softmax (z + e) a = softmax z a * exp (e a) / S := softmax_add_eq z e
  have hS : 0 < S := sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  have hD0 : 0 ≤ D := by
    have := hD (Classical.arbitrary V) (Classical.arbitrary V)
    linarith
  have hSle : ∀ a, S ≤ exp (e a + D) := fun a => by
    calc S ≤ ∑ b, softmax z b * exp (e a + D) := sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hD b a])) (hp b).le
      _ = exp (e a + D) := by rw [← sum_mul, hp1, one_mul]
  have hSge : ∀ a, exp (e a - D) ≤ S := fun a => by
    calc exp (e a - D) = ∑ b, softmax z b * exp (e a - D) := by rw [← sum_mul, hp1, one_mul]
      _ ≤ S := sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hD a b])) (hp b).le
  have hq1 : ∑ a, softmax (z + e) a = 1 := sum_softmax (z + e)
  refine ⟨fun a => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hq, le_div_iff₀ hS]
    calc exp (-D) * softmax z a * S ≤ exp (-D) * softmax z a * exp (e a + D) :=
          mul_le_mul_of_nonneg_left (hSle a) (mul_pos (exp_pos _) (hp a)).le
      _ = softmax z a * exp (e a) := by
          rw [mul_comm (exp (-D)), mul_assoc, ← exp_add]
          ring_nf
  · rw [hq, div_le_iff₀ hS]
    calc softmax z a * exp (e a) = exp D * softmax z a * exp (e a - D) := by
          rw [mul_comm (exp D), mul_assoc, ← exp_add]
          ring_nf
      _ ≤ exp D * softmax z a * S :=
          mul_le_mul_of_nonneg_left (hSge a) (mul_pos (exp_pos _) (hp a)).le
  · refine klDiv_le_ofReal (softmaxPMF_ne_zero _) ?_
    simp only [toReal_softmaxPMF]
    have hlog : ∀ a, log (softmax z a / softmax (z + e) a) = log S - e a := fun a => by
      have : softmax z a / softmax (z + e) a = S / exp (e a) := by
        rw [hq]
        field_simp [(hp a).ne', hS.ne']
      rw [this, log_div hS.ne' (exp_pos _).ne', log_exp]
    have h := sum_mul_exp_le (softmaxPMF z) e hD 1
    simp only [toReal_softmaxPMF, one_mul, one_pow, mul_one] at h
    have hlogS : log S ≤ ∑ a, softmax z a * e a + D ^ 2 / 8 := (log_le_iff_le_exp hS).2 h
    simp only [hlog, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    linarith
  · refine klDiv_le_ofReal (softmaxPMF_ne_zero _) ?_
    simp only [toReal_softmaxPMF]
    have hlog : ∀ a, log (softmax (z + e) a / softmax z a) = e a - log S := fun a => by
      have : softmax (z + e) a / softmax z a = exp (e a) / S := by
        rw [hq]
        field_simp [(hp a).ne', hS.ne']
      rw [this, log_div (exp_pos _).ne' hS.ne', log_exp]
    have h := sum_mul_exp_le (softmaxPMF (z + e)) e hD (-1)
    simp only [toReal_softmaxPMF] at h
    have hinv : ∑ a, softmax (z + e) a * exp (-1 * e a) = S⁻¹ := by
      have hterm : ∀ x, softmax (z + e) x * exp (-1 * e x) = softmax z x * S⁻¹ := fun x => by
        rw [hq, div_mul_eq_mul_div, mul_assoc, ← exp_add,
          show e x + -1 * e x = 0 by ring, exp_zero, mul_one, div_eq_mul_inv]
      simp only [hterm, ← sum_mul, hp1, one_mul]
    rw [hinv] at h
    have hlogS : -log S ≤ -1 * ∑ a, softmax (z + e) a * e a + D ^ 2 * (-1) ^ 2 / 8 := by
      rw [← log_inv]
      exact (log_le_iff_le_exp (inv_pos.2 hS)).2 h
    simp only [hlog, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
    nlinarith
  · obtain ⟨bm, -, hbm⟩ := exists_mem_eq_inf' univ_nonempty e
    obtain ⟨bM, -, hbM⟩ := exists_mem_eq_sup' univ_nonempty e
    have hm : ∀ a, e bm ≤ e a := fun a => hbm ▸ inf'_le _ (mem_univ a)
    have hM : ∀ a, e a ≤ e bM := fun a => hbM ▸ le_sup' _ (mem_univ a)
    have htanh : tanh (D / 4) = (exp (D / 2) - 1) / (exp (D / 2) + 1) := by
      rw [tanh_eq]
      have h2 : exp (D / 2) = exp (D / 4) * exp (D / 4) := by rw [← exp_add]; ring_nf
      have h3 : exp (D / 4) * exp (-(D / 4)) = 1 := by rw [← exp_add]; simp
      rw [div_eq_div_iff (by positivity) (by positivity), h2]
      linear_combination (-2 * exp (D / 4)) * h3
    have htv : tvDist (softmax z) (softmax (z + e)) =
        MathlibExt.Probability.BoundedTiltVariationEnvelope.variation (softmax z)
          (fun a => exp (e a)) := by
      rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
        MathlibExt.Probability.BoundedTiltVariationEnvelope.variation]
      refine congrArg (· / 2) (sum_congr rfl fun a _ => ?_)
      rw [abs_sub_comm, hq]
    rcases (hm bM).eq_or_lt with heq | hlt
    · have hconst : ∀ a, e a = e bm := fun a => le_antisymm (heq ▸ hM a) (hm a)
      have hqp : softmax (z + e) = softmax z := by
        funext a
        rw [hq, hS_def]
        simp only [hconst]
        rw [← sum_mul, hp1, one_mul, mul_div_cancel_right₀ _ (exp_pos _).ne']
      rw [hqp, MathlibExt.Probability.MarkovMixing.tvDist_self, htanh]
      exact div_nonneg (by linarith [one_le_exp (by linarith : 0 ≤ D / 2)]) (by positivity)
    · set A := exp (e bm / 2) with hA_def
      set B := exp (e bM / 2) with hB_def
      have hA : 0 < A := exp_pos _
      have hAB : A < B := exp_lt_exp.2 (by linarith)
      have hcap : ∀ a, A ^ 2 ≤ exp (e a) ∧ exp (e a) ≤ B ^ 2 := fun a => by
        rw [hA_def, hB_def, ← exp_nat_mul, ← exp_nat_mul]
        constructor <;> refine exp_le_exp.2 ?_ <;> push_cast <;> linarith [hm a, hM a]
      have henv := (MathlibExt.Probability.BoundedTiltVariationEnvelope.envelope (softmax z)
        (fun a => exp (e a)) A B hA hAB (fun a => (hp a).le) hp1 hcap).1
      rw [htv, htanh]
      refine henv.trans ?_
      have hkey : B ≤ A * exp (D / 2) := by
        rw [hA_def, hB_def, ← exp_add]
        exact exp_le_exp.2 (by linarith [hD bM bm])
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [exp_pos (D / 2)]

/-- **For logits with errors at most $\varepsilon$ in absolute value after every beginning, both
Kullback–Leibler divergences between the laws of the first $T$ tokens of the exact model and of the
model with errors are at most $T\varepsilon^2/2$, and their total variation is at most
$\varepsilon\sqrt T/2$.** Let $V$ be a finite nonempty set of tokens, $T \ge 0$ an integer and
$\varepsilon$ a real number. For every $t \ge 0$ and every beginning $h \in V^t$ of $t$ tokens let
$z_h \in \mathbb{R}^V$ be the logits of the exact model, and let $P$ be the law of the first $T$
tokens when each token is drawn, after the tokens $h$ drawn before it, from the softmax law
$p_h(a) = e^{z_h(a)}/\sum_b e^{z_h(b)}$. Let $e_h \in \mathbb{R}^V$ be errors with
$|e_h(a)| \le \varepsilon$ for every beginning $h$ and every token $a$, and let $Q$ be the law of
the first $T$ tokens drawn in the same way from the softmax laws of $z_h + e_h$; let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_x \mu(x) \log (\mu(x)/\nu(x))$ be the Kullback–Leibler
divergence in nats and $\mathrm{TV}(\mu, \nu) = \frac12 \sum_x |\mu(x) - \nu(x)|$ the total
variation. Then:

1. $\mathrm{KL}(P \,\|\, Q) \le T\varepsilon^2/2$;
2. $\mathrm{KL}(Q \,\|\, P) \le T\varepsilon^2/2$;
3. $\mathrm{TV}(P, Q) \le \varepsilon\sqrt T/2$.

Source: derived here, except that the bound on the total variation follows from the bounds on the
divergence by Pinsker's inequality: Tsybakov, *Introduction to Nonparametric Estimation* (2009),
Section 2.3 (not read; unverified). -/
theorem logit_errors_many_tokens (z e : (t : ℕ) → (Fin t → V) → V → ℝ) {ε : ℝ}
    (he : ∀ t h a, |e t h a| ≤ ε) (T : ℕ) :
    klDiv (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure
        (seqLaw (fun t h => softmaxPMF (z t h + e t h)) T).toMeasure ≤
      ENNReal.ofReal (T * ε ^ 2 / 2) ∧
    klDiv (seqLaw (fun t h => softmaxPMF (z t h + e t h)) T).toMeasure
        (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure ≤
      ENNReal.ofReal (T * ε ^ 2 / 2) ∧
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) T o).toReal)
        (fun o => (seqLaw (fun t h => softmaxPMF (z t h + e t h)) T o).toReal) ≤
      ε * √T / 2 := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (he 0 (fun i => i.elim0) (Classical.arbitrary V))
  have hD : ∀ t h a b, e t h a - e t h b ≤ 2 * ε := fun t h a b => by
    have h1 := abs_le.1 (he t h a)
    have h2 := abs_le.1 (he t h b)
    linarith
  have hsq : (2 * ε) ^ 2 / 8 = ε ^ 2 / 2 := by ring
  have h1 := klDiv_seqLaw_le (fun t h a => softmaxPMF_ne_zero (z t h + e t h) a)
    (fun t h => hsq ▸ (logit_errors_one_token (z t h) (e t h) (hD t h)).2.1) T
  have h2 := klDiv_seqLaw_le (fun t h a => softmaxPMF_ne_zero (z t h) a)
    (fun t h => hsq ▸ (logit_errors_one_token (z t h) (e t h) (hD t h)).2.2.1) T
  rw [← mul_div_assoc] at h1 h2
  refine ⟨h1, h2, (tvDist_le_of_klDiv_le (by positivity) h1).trans_eq ?_⟩
  rw [show (T : ℝ) * ε ^ 2 / 2 / 2 = (ε * √T / 2) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring]
  exact Real.sqrt_sq (by positivity)

-- The least of two nonnegative numbers is at most the geometric mean.
private theorem min_le_sqrt_mul_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ √x * √y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    calc x = √x * √x := (Real.mul_self_sqrt hx).symm
      _ ≤ √x * √y := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
  · rw [min_eq_right h]
    calc y = √y * √y := (Real.mul_self_sqrt hy).symm
      _ ≤ √x * √y := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

-- The Bhattacharyya coefficient of a fair coin and a coin with the probabilities
-- `(1 ± t) / 2`, `|t| < 1`, is at most `1 - t² / 8`.
private theorem coin_affinity_le {t : ℝ} (ht : t ^ 2 < 1) :
    √(1 / 2) * √((1 + t) / 2) + √(1 / 2) * √((1 - t) / 2) ≤ 1 - t ^ 2 / 8 := by
  have h1 : -1 < t ∧ t < 1 := by constructor <;> nlinarith
  set x := √(1 / 2) * √((1 + t) / 2) with hx_def
  set y := √(1 / 2) * √((1 - t) / 2) with hy_def
  have hx0 : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hy0 : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 = (1 + t) / 4 := by
    rw [hx_def, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    ring
  have hy2 : y ^ 2 = (1 - t) / 4 := by
    rw [hy_def, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    ring
  have hxy : x * y ≤ (1 - t ^ 2 / 2) / 4 := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg hx0 hy0) (by nlinarith) two_ne_zero).1 ?_
    rw [mul_pow, hx2, hy2]
    nlinarith [sq_nonneg (t ^ 2)]
  refine (pow_le_pow_iff_left₀ (add_nonneg hx0 hy0) (by nlinarith) two_ne_zero).1 ?_
  nlinarith [sq_nonneg (t ^ 2)]

/-- **For every real $\varepsilon$ and every integer $T \ge 0$, the law of $T$ tosses of a fair coin
and the law of $T$ tosses of the coin with the logits $\varepsilon$ for heads and $-\varepsilon$ for
tails, which comes up heads with probability $1/2 + q$ with $q = \tanh(\varepsilon)/2$, are at total
variation at least $1 - e^{-Tq^2/2}$.** Let the two tokens be heads and tails. Let $P$ be the law of
$T$ tokens drawn one at a time, each from the softmax law of the logits $0$ and $0$, that is $T$
independent tosses of a fair coin, and let $Q$ be the law of $T$ tokens drawn in the same way from
the softmax law of the logits $\varepsilon$ for heads and $-\varepsilon$ for tails, whose errors are
at most $|\varepsilon|$. Let $q = \tanh(\varepsilon)/2$ and
$\mathrm{TV}(P, Q) = \frac12 \sum_o |P(o) - Q(o)|$, the sum over the $2^T$ sequences $o$. Then:

1. the second coin comes up heads with probability
   $e^{\varepsilon}/(e^{\varepsilon} + e^{-\varepsilon}) = 1/2 + q$;
2. $\mathrm{TV}(P, Q) \ge 1 - e^{-Tq^2/2}$.

Source: derived here. -/
theorem fair_coins_against_shifted_logits (ε : ℝ) (T : ℕ) :
    softmax (fun b : Bool => if b then ε else -ε) true = 1 / 2 + tanh ε / 2 ∧
    1 - exp (-(T * (tanh ε / 2) ^ 2 / 2)) ≤
      tvDist (fun o => (seqLaw (fun _ _ => softmaxPMF fun _ : Bool => (0 : ℝ)) T o).toReal)
        (fun o => (seqLaw (fun _ _ => softmaxPMF fun b : Bool => if b then ε else -ε) T
          o).toReal) := by
  have hsm : softmax (fun b : Bool => if b then ε else -ε) true = 1 / 2 + tanh ε / 2 := by
    rw [softmax, Fintype.sum_bool, tanh_eq]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  refine ⟨hsm, ?_⟩
  set μ := softmaxPMF fun _ : Bool => (0 : ℝ) with hμ_def
  set ν := softmaxPMF fun b : Bool => if b then ε else -ε with hν_def
  set t := tanh ε with ht_def
  have hμ : ∀ b, (μ b).toReal = 1 / 2 := fun b => by
    rw [hμ_def, toReal_softmaxPMF, softmax, Fintype.sum_bool]
    norm_num
  have hνt : (ν true).toReal = (1 + t) / 2 := by
    rw [hν_def, toReal_softmaxPMF, hsm]
    ring
  have hνf : (ν false).toReal = (1 - t) / 2 := by
    have h := sum_toReal_pmf ν
    rw [Fintype.sum_bool, hνt] at h
    linarith
  have hprod : ∀ (κ : PMF Bool) (o : Fin T → Bool),
      (seqLaw (fun _ _ => κ) T o).toReal = ∏ i, (κ (o i)).toReal := fun κ o => by
    rw [Cslib.MachineLearning.TokenLevelKL.seqLaw_apply, ENNReal.toReal_prod]
  have hmin := MathlibExt.Probability.FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist
    (sum_toReal_pmf (seqLaw (fun _ _ => μ) T)) (sum_toReal_pmf (seqLaw (fun _ _ => ν) T))
  have hle : ∑ o, min (seqLaw (fun _ _ => μ) T o).toReal (seqLaw (fun _ _ => ν) T o).toReal ≤
      (∑ b, √((μ b).toReal) * √((ν b).toReal)) ^ T := by
    calc _ ≤ ∑ o : Fin T → Bool, √(∏ i, (μ (o i)).toReal) * √(∏ i, (ν (o i)).toReal) :=
          sum_le_sum fun o _ => by
            rw [← hprod μ o, ← hprod ν o]
            exact min_le_sqrt_mul_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [Real.sqrt_prod _ (fun i _ => ENNReal.toReal_nonneg), ← prod_mul_distrib]
          exact (Fintype.sum_pow (fun b => √((μ b).toReal) * √((ν b).toReal)) T).symm
  have hBC : ∑ b, √((μ b).toReal) * √((ν b).toReal) ≤ 1 - t ^ 2 / 8 := by
    rw [Fintype.sum_bool, hμ, hμ, hνt, hνf]
    exact coin_affinity_le (tanh_sq_lt_one ε)
  have hBC0 : 0 ≤ ∑ b, √((μ b).toReal) * √((ν b).toReal) :=
    sum_nonneg fun b _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h18 : 0 ≤ 1 - t ^ 2 / 8 := by nlinarith [tanh_sq_lt_one ε]
  have hexp : (1 - t ^ 2 / 8) ^ T ≤ exp (-(T * (t / 2) ^ 2 / 2)) := by
    calc (1 - t ^ 2 / 8) ^ T ≤ exp (-(t ^ 2 / 8)) ^ T :=
          pow_le_pow_left₀ h18 (by linarith [add_one_le_exp (-(t ^ 2 / 8))]) T
      _ = exp (-(T * (t / 2) ^ 2 / 2)) := by
          rw [← exp_nat_mul]
          ring_nf
  have hpow := pow_le_pow_left₀ hBC0 hBC T
  linarith

-- A tangent bound: `(2 + x - s / m) / m ≤ exp x / s` for `s, m > 0`.
private theorem two_add_sub_div_le {x s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    (2 + x - s / m) / m ≤ exp x / s := by
  have h1 : exp (-log m) * (1 + (x - log s) - -log m) ≤ exp (x - log s) := by
    have := add_one_le_exp (x - log s - -log m)
    calc exp (-log m) * (1 + (x - log s) - -log m)
        = exp (-log m) * (x - log s - -log m + 1) := by ring
      _ ≤ exp (-log m) * exp (x - log s - -log m) :=
          mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = exp (x - log s) := by rw [← exp_add]; ring_nf
  have h2 : log (s / m) ≤ s / m - 1 := log_le_sub_one_of_pos (div_pos hs hm)
  rw [log_div hs.ne' hm.ne'] at h2
  rw [exp_sub, exp_log hs, exp_neg, exp_log hm] at h1
  calc (2 + x - s / m) / m ≤ m⁻¹ * (1 + (x - log s) - -log m) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hm.le)
    _ ≤ exp x / s := h1

omit [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
-- `1 ≤ (∑ w y) (∑ w / y)` for weights `w ≥ 0` of sum `1` and `y > 0` (Cauchy–Schwarz).
private theorem one_le_sum_mul_sum_div (w y : V → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hy : ∀ a, 0 < y a) : 1 ≤ (∑ a, w a * y a) * ∑ a, w a / y a := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun a => √(w a * y a)) (fun a => √(w a / y a))
  have hfg : ∀ a, √(w a * y a) * √(w a / y a) = w a := fun a => by
    rw [← Real.sqrt_mul (mul_nonneg (hw a) (hy a).le),
      show w a * y a * (w a / y a) = w a ^ 2 by field_simp [(hy a).ne']]
    exact Real.sqrt_sq (hw a)
  simp only [hfg, hw1, one_pow] at h
  simpa only [Real.sq_sqrt (mul_nonneg (hw _) (hy _).le),
    Real.sq_sqrt (div_nonneg (hw _) (hy _).le)] using h

-- Hoeffding's lemma (Mathlib): a random variable with mean `0` and values in `[-c, c]` almost
-- surely has `E exp Y ≤ exp (c² / 2)`.
private theorem integral_exp_le_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ} (hY : AEMeasurable Y μ)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (-c) c) (h0 : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, exp (Y ω) ∂μ ≤ exp (c ^ 2 / 2) := by
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hY hb h0).mgf_le 1
  simp only [mgf, one_mul, one_pow, mul_one] at h
  refine h.trans_eq ?_
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  rw [show c - -c = 2 * c by ring, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero, sq_abs]

/-- **For random logits $r$ on a finite nonempty set of tokens, with mean $z$ and
$|r(a) - z(a)| \le \varepsilon$ for every token $a$ almost surely, under any joint law of the
coordinates, the mean $\bar p$ of the softmax law of $r$ and the softmax law $p$ of $z$ satisfy
$e^{-\varepsilon^2/2} \le \bar p(a)/p(a) \le e^{2\varepsilon^2}$ for every token, and both
Kullback–Leibler divergences between $p$ and $\bar p$ are at most $25\varepsilon^4/32$.** Let $V$ be
a finite nonempty set of tokens, $z \in \mathbb{R}^V$, $\varepsilon$ a real number and $\rho$ a
probability law of random logits $r \in \mathbb{R}^V$ with $\mathbb{E}[r(a)] = z(a)$ for every token
$a$ and, almost surely, $|r(a) - z(a)| \le \varepsilon$ for every token $a$; the coordinates of $r$
may depend on each other in any way. Let $p(a) = e^{z(a)}/\sum_b e^{z(b)}$ and
$\bar p(a) = \mathbb{E}[e^{r(a)}/\sum_b e^{r(b)}]$, and let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_x \mu(x) \log (\mu(x)/\nu(x))$ be the Kullback–Leibler
divergence in nats. Then:

1. $e^{-\varepsilon^2/2} p(a) \le \bar p(a) \le e^{2\varepsilon^2} p(a)$ for every token $a$;
2. $\mathrm{KL}(p \,\|\, \bar p) \le 25\varepsilon^4/32$;
3. $\mathrm{KL}(\bar p \,\|\, p) \le 25\varepsilon^4/32$.

Source: derived here. -/
theorem mean_zero_errors_one_token (z : V → ℝ) (ρ : ProbabilityMeasure (V → ℝ)) {ε : ℝ}
    (hmean : ∀ a, ∫ r, r a ∂(ρ : Measure (V → ℝ)) = z a)
    (hbound : ∀ᵐ r ∂(ρ : Measure (V → ℝ)), ∀ a, |r a - z a| ≤ ε) :
    (∀ a, exp (-(ε ^ 2 / 2)) * softmax z a ≤ (averagedPMF ρ a).toReal ∧
      (averagedPMF ρ a).toReal ≤ exp (2 * ε ^ 2) * softmax z a) ∧
    klDiv (softmaxPMF z).toMeasure (averagedPMF ρ).toMeasure ≤
      ENNReal.ofReal (25 * ε ^ 4 / 32) ∧
    klDiv (averagedPMF ρ).toMeasure (softmaxPMF z).toMeasure ≤
      ENNReal.ofReal (25 * ε ^ 4 / 32) := by
  set μ : Measure (V → ℝ) := (ρ : Measure (V → ℝ)) with hμ_def
  have hp := softmax_pos z
  have hp1 := sum_softmax z
  have hε : 0 ≤ ε := by
    obtain ⟨r, hr⟩ := hbound.exists
    exact (abs_nonneg _).trans (hr (Classical.arbitrary V))
  have hX : ∀ a, ∀ᵐ r ∂μ, r a - z a ∈ Set.Icc (-ε) ε := fun a =>
    hbound.mono fun r hr => abs_le.1 (hr a)
  have hXm : ∀ a, Measurable fun r : V → ℝ => r a - z a := fun a =>
    (measurable_pi_apply a).sub_const _
  have hXint : ∀ a, Integrable (fun r : V → ℝ => r a - z a) μ := fun a =>
    Integrable.of_mem_Icc (-ε) ε (hXm a).aemeasurable (hX a)
  have hX0 : ∀ a, ∫ r, (r a - z a) ∂μ = 0 := fun a => by
    have hint : Integrable (fun r : V → ℝ => r a) μ :=
      ((hXint a).add (integrable_const (z a))).congr
        (Filter.Eventually.of_forall fun r => sub_add_cancel (r a) (z a))
    rw [integral_sub hint (integrable_const _), hmean a, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hexpint : ∀ (Y : (V → ℝ) → ℝ) (c : ℝ), Measurable Y →
      (∀ᵐ r ∂μ, Y r ∈ Set.Icc (-c) c) → Integrable (fun r => exp (Y r)) μ :=
    fun Y c hY hb => Integrable.of_mem_Icc 0 (exp c) (measurable_exp.comp hY).aemeasurable
      (hb.mono fun r hr => ⟨(exp_pos _).le, exp_le_exp.2 hr.2⟩)
  set S : (V → ℝ) → ℝ := fun r => ∑ b, softmax z b * exp (r b - z b) with hS_def
  have hSpos : ∀ r, 0 < S r := fun r =>
    sum_pos (fun b _ => mul_pos (hp b) (exp_pos _)) univ_nonempty
  have hsm : ∀ r a, softmax r a = softmax z a * (exp (r a - z a) / S r) := fun r a => by
    have := softmax_add_eq z (r - z) a
    rw [add_sub_cancel] at this
    rw [this, mul_div_assoc]
    rfl
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun b _ => measurable_const.mul (measurable_exp.comp (hXm b))
  have hSb : ∀ᵐ r ∂μ, S r ∈ Set.Icc (exp (-ε)) (exp ε) := hbound.mono fun r hr => by
    constructor
    · calc exp (-ε) = ∑ b, softmax z b * exp (-ε) := by rw [← sum_mul, hp1, one_mul]
        _ ≤ S r := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (exp_le_exp.2 (abs_le.1 (hr b)).1) (hp b).le
    · calc S r ≤ ∑ b, softmax z b * exp ε := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (exp_le_exp.2 (abs_le.1 (hr b)).2) (hp b).le
        _ = exp ε := by rw [← sum_mul, hp1, one_mul]
  have hSint : Integrable S μ := Integrable.of_mem_Icc _ _ hSm.aemeasurable hSb
  set m := ∫ r, S r ∂μ with hm_def
  have hm_pos : 0 < m := by
    have h := integral_mono_ae (integrable_const (exp (-ε))) hSint (hSb.mono fun r hr => hr.1)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    exact (exp_pos _).trans_le h
  have hm_le : m ≤ exp (ε ^ 2 / 2) := by
    rw [hm_def, hS_def, integral_finsetSum _ fun b _ =>
      (hexpint _ ε (hXm b) (hX b)).const_mul _]
    calc ∑ b, ∫ r, softmax z b * exp (r b - z b) ∂μ ≤ ∑ b, softmax z b * exp (ε ^ 2 / 2) := by
          refine sum_le_sum fun b _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (integral_exp_le_of_mem_Icc (hXm b).aemeasurable (hX b) (hX0 b)) (hp b).le
      _ = exp (ε ^ 2 / 2) := by rw [← sum_mul, hp1, one_mul]
  have hratio : ∀ a, exp (-(ε ^ 2 / 2)) * softmax z a ≤ (averagedPMF ρ a).toReal ∧
      (averagedPMF ρ a).toReal ≤ exp (2 * ε ^ 2) * softmax z a := fun a => by
    rw [toReal_averagedPMF]
    constructor
    · have hlow : ∀ r, softmax z a * (2 / m) + softmax z a / m * (r a - z a) -
          softmax z a / m ^ 2 * S r ≤ softmax r a := fun r => by
        rw [hsm r a]
        calc softmax z a * (2 / m) + softmax z a / m * (r a - z a) - softmax z a / m ^ 2 * S r
            = softmax z a * ((2 + (r a - z a) - S r / m) / m) := by
              field_simp
          _ ≤ softmax z a * (exp (r a - z a) / S r) :=
              mul_le_mul_of_nonneg_left (two_add_sub_div_le (hSpos r) hm_pos) (hp a).le
      have hlint : Integrable (fun r : V → ℝ => softmax z a * (2 / m) +
          softmax z a / m * (r a - z a) - softmax z a / m ^ 2 * S r) μ :=
        ((integrable_const _).add ((hXint a).const_mul _)).sub (hSint.const_mul _)
      have hint := integral_mono hlint (integrable_softmax_apply ρ a) hlow
      have hA : Integrable (fun r : V → ℝ => softmax z a * (2 / m) +
          softmax z a / m * (r a - z a)) μ := (integrable_const _).add ((hXint a).const_mul _)
      have hB : Integrable (fun r : V → ℝ => softmax z a / m ^ 2 * S r) μ := hSint.const_mul _
      rw [integral_sub hA hB,
        integral_add (integrable_const _) ((hXint a).const_mul _), integral_const,
        integral_const_mul, integral_const_mul, hX0 a, probReal_univ, smul_eq_mul,
        one_mul] at hint
      refine le_trans ?_ hint
      rw [← hm_def]
      have hinv : exp (-(ε ^ 2 / 2)) ≤ 1 / m := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hm_pos hm_le
      calc exp (-(ε ^ 2 / 2)) * softmax z a ≤ 1 / m * softmax z a :=
            mul_le_mul_of_nonneg_right hinv (hp a).le
        _ = _ := by field_simp; ring
    · have hup : ∀ r, softmax r a ≤
          softmax z a * ∑ b, softmax z b * exp ((r a - z a) - (r b - z b)) := fun r => by
        rw [hsm r a]
        refine mul_le_mul_of_nonneg_left ?_ (hp a).le
        have hcs := one_le_sum_mul_sum_div (softmax z) (fun b => exp (r b - z b))
          (fun b => (hp b).le) hp1 (fun b => exp_pos _)
        have hinv : 1 / S r ≤ ∑ b, softmax z b / exp (r b - z b) := by
          rw [div_le_iff₀ (hSpos r)]
          linarith [mul_comm (S r) (∑ b, softmax z b / exp (r b - z b))]
        calc exp (r a - z a) / S r = exp (r a - z a) * (1 / S r) := by ring
          _ ≤ exp (r a - z a) * ∑ b, softmax z b / exp (r b - z b) :=
              mul_le_mul_of_nonneg_left hinv (exp_pos _).le
          _ = ∑ b, softmax z b * exp ((r a - z a) - (r b - z b)) := by
              rw [mul_sum]
              refine sum_congr rfl fun b _ => ?_
              rw [show exp ((r a - z a) - (r b - z b)) = exp (r a - z a) / exp (r b - z b) from
                exp_sub _ _]
              ring
      have hYm : ∀ b, Measurable fun r : V → ℝ => (r a - z a) - (r b - z b) := fun b =>
        (hXm a).sub (hXm b)
      have hYb : ∀ b, ∀ᵐ r ∂μ, (r a - z a) - (r b - z b) ∈ Set.Icc (-(2 * ε)) (2 * ε) :=
        fun b => (hX a).mp ((hX b).mono fun r hb ha => ⟨by linarith [ha.1, hb.2],
          by linarith [ha.2, hb.1]⟩)
      have hYint : ∀ b, Integrable (fun r : V → ℝ => exp ((r a - z a) - (r b - z b))) μ :=
        fun b => hexpint _ _ (hYm b) (hYb b)
      have hsumint : Integrable (fun r : V → ℝ =>
          softmax z a * ∑ b, softmax z b * exp ((r a - z a) - (r b - z b))) μ :=
        (integrable_finsetSum _ fun b _ => (hYint b).const_mul _).const_mul _
      refine (integral_mono (integrable_softmax_apply ρ a) hsumint hup).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun b _ => (hYint b).const_mul _]
      calc softmax z a * ∑ b, ∫ r, softmax z b * exp ((r a - z a) - (r b - z b)) ∂μ
          ≤ softmax z a * ∑ b, softmax z b * exp ((2 * ε) ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (hp a).le
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (integral_exp_le_of_mem_Icc (hYm b).aemeasurable
              (hYb b) ?_) (hp b).le
            rw [integral_sub (hXint a) (hXint b), hX0 a, hX0 b, sub_self]
        _ = exp (2 * ε ^ 2) * softmax z a := by
            rw [← sum_mul, hp1, one_mul, mul_comm]
            congr 2
            ring
  set e' : V → ℝ := fun a => log ((averagedPMF ρ a).toReal / softmax z a) with he'_def
  have hpbar : ∀ a, 0 < (averagedPMF ρ a).toReal := fun a =>
    (mul_pos (exp_pos _) (hp a)).trans_le (hratio a).1
  have hsoft : ∀ a, softmax (z + e') a = (averagedPMF ρ a).toReal := fun a => by
    rw [softmax_add_eq]
    simp only [he'_def, exp_log (div_pos (hpbar _) (hp _))]
    have h1 : ∑ b, softmax z b * ((averagedPMF ρ b).toReal / softmax z b) = 1 := by
      simp_rw [mul_div_cancel₀ _ (hp _).ne']
      exact sum_toReal_pmf _
    rw [h1, div_one, mul_div_cancel₀ _ (hp a).ne']
  have hPMF : softmaxPMF (z + e') = averagedPMF ρ := PMF.ext fun a => by
    rw [softmaxPMF, PMF.ofFintype_apply, hsoft, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hspread : ∀ a b, e' a - e' b ≤ 5 * ε ^ 2 / 2 := fun a b => by
    have ha : e' a ≤ 2 * ε ^ 2 := by
      rw [he'_def, log_le_iff_le_exp (div_pos (hpbar a) (hp a)), div_le_iff₀ (hp a)]
      exact (hratio a).2
    have hb : -(ε ^ 2 / 2) ≤ e' b := by
      rw [he'_def, le_log_iff_exp_le (div_pos (hpbar b) (hp b)), le_div_iff₀ (hp b)]
      exact (hratio b).1
    linarith
  have h1 := logit_errors_one_token z e' hspread
  rw [hPMF, show (5 * ε ^ 2 / 2) ^ 2 / 8 = 25 * ε ^ 4 / 32 by ring] at h1
  exact ⟨hratio, h1.2.1, h1.2.2.1⟩

/-- **If after every beginning the logits are random with mean the exact logits and errors at most
$\varepsilon$ almost surely, under any joint law of the coordinates, both Kullback–Leibler
divergences between the law of the first $T$ tokens of the exact model and the law of the first $T$
tokens drawn from the mean softmax laws are at most $25T\varepsilon^4/32$, and their total variation
is at most $(5/8)\varepsilon^2\sqrt T$.** Let $V$ be a finite nonempty set of tokens, $T \ge 0$ an
integer and $\varepsilon$ a real number. For every $t \ge 0$ and every beginning $h \in V^t$ of $t$
tokens let $z_h \in \mathbb{R}^V$ be the logits of the exact model, and let $P$ be the law of the
first $T$ tokens when each token is drawn, after the tokens $h$ drawn before it, from the softmax
law $p_h(a) = e^{z_h(a)}/\sum_b e^{z_h(b)}$. For every beginning $h$ let $\rho_h$ be a probability
law of random logits $r \in \mathbb{R}^V$ with $\mathbb{E}[r(a)] = z_h(a)$ for every token $a$ and,
almost surely, $|r(a) - z_h(a)| \le \varepsilon$ for every token $a$. Let
$\bar p_h(a) = \mathbb{E}[e^{r(a)}/\sum_b e^{r(b)}]$ for $r$ drawn from $\rho_h$, and let $R$ be the
law of the first $T$ tokens when each token is drawn, after the tokens $h$ drawn before it, from
$\bar p_h$; let $\mathrm{KL}(\mu \,\|\, \nu) = \sum_x \mu(x) \log (\mu(x)/\nu(x))$ be the
Kullback–Leibler divergence in nats and $\mathrm{TV}(\mu, \nu) = \frac12 \sum_x |\mu(x) - \nu(x)|$
the total variation. Then:

1. $\mathrm{KL}(P \,\|\, R) \le 25T\varepsilon^4/32$;
2. $\mathrm{KL}(R \,\|\, P) \le 25T\varepsilon^4/32$;
3. $\mathrm{TV}(P, R) \le (5/8)\varepsilon^2\sqrt T$.

Source: derived here, except that the bound on the total variation follows from the bounds on the
divergence by Pinsker's inequality: Tsybakov, *Introduction to Nonparametric Estimation* (2009),
Section 2.3 (not read; unverified). -/
theorem fresh_mean_zero_errors_many_tokens (z : (t : ℕ) → (Fin t → V) → V → ℝ)
    (ρ : (t : ℕ) → (Fin t → V) → ProbabilityMeasure (V → ℝ)) {ε : ℝ}
    (hmean : ∀ t h a, ∫ r, r a ∂(ρ t h : Measure (V → ℝ)) = z t h a)
    (hbound : ∀ t h, ∀ᵐ r ∂(ρ t h : Measure (V → ℝ)), ∀ a, |r a - z t h a| ≤ ε) (T : ℕ) :
    klDiv (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure
        (seqLaw (fun t h => averagedPMF (ρ t h)) T).toMeasure ≤
      ENNReal.ofReal (T * (25 * ε ^ 4 / 32)) ∧
    klDiv (seqLaw (fun t h => averagedPMF (ρ t h)) T).toMeasure
        (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure ≤
      ENNReal.ofReal (T * (25 * ε ^ 4 / 32)) ∧
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) T o).toReal)
        (fun o => (seqLaw (fun t h => averagedPMF (ρ t h)) T o).toReal) ≤
      5 / 8 * ε ^ 2 * √T := by
  have hε : 0 ≤ ε := by
    obtain ⟨r, hr⟩ := (hbound 0 fun i => i.elim0).exists
    exact (abs_nonneg _).trans (hr (Classical.arbitrary V))
  have hone := fun t h => mean_zero_errors_one_token (z t h) (ρ t h) (hmean t h) (hbound t h)
  have hne : ∀ t h a, averagedPMF (ρ t h) a ≠ 0 := fun t h a h0 => by
    have := ((hone t h).1 a).1
    rw [h0, ENNReal.toReal_zero] at this
    linarith [mul_pos (exp_pos (-(ε ^ 2 / 2))) (softmax_pos (z t h) a)]
  have h1 := klDiv_seqLaw_le hne (fun t h => (hone t h).2.1) T
  have h2 := klDiv_seqLaw_le (fun t h a => softmaxPMF_ne_zero (z t h) a)
    (fun t h => (hone t h).2.2) T
  refine ⟨h1, h2, (tvDist_le_of_klDiv_le (by positivity) h1).trans_eq ?_⟩
  rw [show (T : ℝ) * (25 * ε ^ 4 / 32) / 2 = (5 / 8 * ε ^ 2 * √T) ^ 2 by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring]
  exact Real.sqrt_sq (by positivity)

open Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding
  (law IsRoundingPair stochastic_rounding_specification) in
/-- **For a grid of step $g > 0$, the bounds for rounding every logit to a nearest point of the grid
are $Tg^2/8$ on the divergence and $g\sqrt T/4$ on the total variation of the laws of the first $T$
tokens. For rounding at random to one of the two nearest points with mean the logit, under any joint
law of the coordinates, the bounds are $25Tg^4/32$ and $(5/8)g^2\sqrt T$. The coefficient of $T$ in
the divergence bound is smaller for rounding at random exactly when $g < 2/5$. For $T \ge 1$, the
total variation bound is smaller exactly when $g < 2/5$.** Let $V$ be a finite nonempty set of
tokens, $T \ge 0$ an integer and $g > 0$ the step of the grid $\{gk : k \in \mathbb{Z}\}$. For every
$t \ge 0$ and every beginning $h \in V^t$ of $t$ tokens let $z_h \in \mathbb{R}^V$ be the logits of
the exact model, and let $P$ be the law of the first $T$ tokens when each token is drawn, after the
tokens $h$ drawn before it, from the softmax law $p_h(a) = e^{z_h(a)}/\sum_b e^{z_h(b)}$. Let $N$ be
the law of the first $T$ tokens drawn in the same way from the softmax laws of the logits
$g\,\mathrm{round}(z_h(a)/g)$, where $\mathrm{round}(x)$ is the integer nearest to $x$, the larger
one at a tie. For every beginning $h$ let $\rho_h$ be a probability law of random logits $r \in
\mathbb{R}^V$ whose every coordinate $r(a)$ has the law of rounding at random: with $x = z_h(a)$,
$\ell = g\lfloor x/g \rfloor$ and $u = g\lceil x/g \rceil$, the value $u$ with probability $(x -
\ell)/(u - \ell)$ and $\ell$ otherwise when $\ell < u$, and the value $x$ when $x$ is on the grid;
the coordinates may depend on each other in any way. Let $R$ be the law of the first $T$ tokens
drawn one at a time from the laws $\bar p_h(a) = \mathbb{E}[e^{r(a)}/\sum_b e^{r(b)}]$, $r$ drawn
from $\rho_h$; let $\mathrm{KL}(\mu \,\|\, \nu) = \sum_x \mu(x) \log (\mu(x)/\nu(x))$ be the
Kullback–Leibler divergence in nats and $\mathrm{TV}(\mu, \nu) = \frac12 \sum_x |\mu(x) - \nu(x)|$
the total variation. Then:

1. $\mathrm{KL}(P \,\|\, N) \le Tg^2/8$;
2. $\mathrm{TV}(P, N) \le g\sqrt T/4$;
3. $\mathrm{KL}(P \,\|\, R) \le 25Tg^4/32$;
4. $\mathrm{TV}(P, R) \le (5/8)g^2\sqrt T$;
5. $25g^4/32 < g^2/8$ exactly when $g < 2/5$;
6. if $T \ge 1$, then $(5/8)g^2\sqrt T < g\sqrt T/4$ exactly when $g < 2/5$.

Source: derived here, except that the two bounds on the total variation follow from the bounds on
the divergence by Pinsker's inequality: Tsybakov, *Introduction to Nonparametric Estimation* (2009),
Section 2.3 (not read; unverified). -/
theorem rounding_to_a_grid (z : (t : ℕ) → (Fin t → V) → V → ℝ) {g : ℝ}
    (hg : 0 < g) (ρ : (t : ℕ) → (Fin t → V) → ProbabilityMeasure (V → ℝ))
    (hρ : ∀ t h a, (ρ t h : Measure (V → ℝ)).map (fun r => r a) =
      law (z t h a) (g * ⌊z t h a / g⌋) (g * ⌈z t h a / g⌉)) (T : ℕ) :
    klDiv (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure
        (seqLaw (fun t h => softmaxPMF fun a => g * round (z t h a / g)) T).toMeasure ≤
      ENNReal.ofReal (T * (g ^ 2 / 8)) ∧
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) T o).toReal)
        (fun o => (seqLaw (fun t h => softmaxPMF fun a => g * round (z t h a / g)) T
          o).toReal) ≤ g * √T / 4 ∧
    klDiv (seqLaw (fun t h => softmaxPMF (z t h)) T).toMeasure
        (seqLaw (fun t h => averagedPMF (ρ t h)) T).toMeasure ≤
      ENNReal.ofReal (T * (25 * g ^ 4 / 32)) ∧
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) T o).toReal)
        (fun o => (seqLaw (fun t h => averagedPMF (ρ t h)) T o).toReal) ≤
      5 / 8 * g ^ 2 * √T ∧
    (25 * g ^ 4 / 32 < g ^ 2 / 8 ↔ g < 2 / 5) ∧
    (0 < T → (5 / 8 * g ^ 2 * √T < g * √T / 4 ↔ g < 2 / 5)) := by
  -- rounding to the nearest point
  set e : (t : ℕ) → (Fin t → V) → V → ℝ := fun t h a => g * round (z t h a / g) - z t h a
    with he_def
  have he : ∀ t h a, |e t h a| ≤ g / 2 := fun t h a => by
    have h1 := abs_sub_round (z t h a / g)
    have h2 : e t h a = -g * (z t h a / g - round (z t h a / g)) := by
      rw [he_def]
      field_simp
      ring
    rw [h2, abs_mul, abs_neg, abs_of_pos hg]
    nlinarith [abs_nonneg (z t h a / g - round (z t h a / g))]
  have hfun : (fun t h => softmaxPMF (z t h + e t h)) =
      fun t h => softmaxPMF fun a => g * round (z t h a / g) := by
    funext t h
    congr 1
    funext a
    simp only [Pi.add_apply, he_def]
    ring
  have hnear := logit_errors_many_tokens z e he T
  rw [hfun] at hnear
  -- rounding at random
  have hrand : ∀ t h, (∀ a, ∫ r, r a ∂(ρ t h : Measure (V → ℝ)) = z t h a) ∧
      ∀ᵐ r ∂(ρ t h : Measure (V → ℝ)), ∀ a, |r a - z t h a| ≤ g := fun t h => by
    have hpair : ∀ a, IsRoundingPair {y : ℝ | ∃ k : ℤ, y = g * k} (z t h a)
        (g * ⌊z t h a / g⌋) (g * ⌈z t h a / g⌉) := fun a => by
      set x := z t h a
      refine ⟨⟨⟨⟨⌊x / g⌋, rfl⟩, ?_⟩, ?_⟩, ⟨⟨⟨⌈x / g⌉, rfl⟩, ?_⟩, ?_⟩⟩
      · calc g * ⌊x / g⌋ ≤ g * (x / g) := mul_le_mul_of_nonneg_left (Int.floor_le _) hg.le
          _ = x := mul_div_cancel₀ _ hg.ne'
      · rintro y ⟨⟨k, rfl⟩, hk⟩
        refine mul_le_mul_of_nonneg_left ?_ hg.le
        exact_mod_cast Int.le_floor.2 ((le_div_iff₀' hg).2 hk)
      · calc x = g * (x / g) := (mul_div_cancel₀ _ hg.ne').symm
          _ ≤ g * ⌈x / g⌉ := mul_le_mul_of_nonneg_left (Int.le_ceil _) hg.le
      · rintro y ⟨⟨k, rfl⟩, hk⟩
        refine mul_le_mul_of_nonneg_left ?_ hg.le
        exact_mod_cast Int.ceil_le.2 ((div_le_iff₀' hg).2 hk)
    have hspec := fun a => stochastic_rounding_specification.1 _ _ _ _ (hpair a)
    have hmeas : ∀ a, AEMeasurable (fun r : V → ℝ => r a) (ρ t h : Measure (V → ℝ)) :=
      fun a => (measurable_pi_apply a).aemeasurable
    refine ⟨fun a => ?_, ae_all_iff.2 fun a => ?_⟩
    · have hm := integral_map (μ := (ρ t h : Measure (V → ℝ))) (hmeas a) (f := id)
        aestronglyMeasurable_id
      rw [hρ t h a] at hm
      simp only [id] at hm
      rw [← hm]
      exact (hspec a).2.2.2.2.2.2
    · have hgap : g * (⌈z t h a / g⌉ : ℝ) - g * ⌊z t h a / g⌋ ≤ g := by
        rw [← mul_sub]
        have := Int.ceil_le_floor_add_one (z t h a / g)
        have h' : (⌈z t h a / g⌉ : ℝ) - ⌊z t h a / g⌋ ≤ 1 := by
          rw [sub_le_iff_le_add']
          exact_mod_cast this
        nlinarith
      have hlo := (hpair a).1.1.2
      have hup := (hpair a).2.1.2
      have hlaw : ∀ᵐ y ∂(law (z t h a) (g * ⌊z t h a / g⌋) (g * ⌈z t h a / g⌉)),
          |y - z t h a| ≤ g := (hspec a).2.2.2.1.mono fun y hy => by
        simp only [Set.mem_Iic, Set.mem_Ici] at hlo hup
        rcases hy.2 with rfl | rfl
        · rw [abs_le]
          constructor <;> linarith
        · rw [abs_le]
          constructor <;> linarith
      rw [← hρ t h a] at hlaw
      exact (ae_map_iff (hmeas a) (measurableSet_le (by fun_prop) measurable_const)).1 hlaw
  have hfresh := fresh_mean_zero_errors_many_tokens z ρ (fun t h => (hrand t h).1)
    (fun t h => (hrand t h).2) T
  refine ⟨?_, ?_, hfresh.1, hfresh.2.2, ?_, fun hT => ?_⟩
  · convert hnear.1 using 2
    ring
  · convert hnear.2.2 using 1
    ring
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have hg2 : 4 / 25 ≤ g ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg g) (sub_nonneg.2 hg2)]
    · intro h
      have hg2 : g ^ 2 < 4 / 25 := by nlinarith
      nlinarith [mul_pos (pow_pos hg 2) (by linarith : (0 : ℝ) < 4 / 25 - g ^ 2)]
  · have hT' : 0 < √(T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hT)
    rw [show 5 / 8 * g ^ 2 * √T = 5 / 8 * g ^ 2 * √T by ring,
      show g * √T / 4 = g / 4 * √T by ring, mul_lt_mul_iff_of_pos_right hT']
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

end Cslib.MachineLearning.LanguageModels.RoundedLogits
