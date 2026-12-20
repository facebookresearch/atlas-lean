/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AzumaInequality
public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.EValues
public import MathlibExt.Probability.Statistics.Sequential.SubGaussianBoundary

/-!
# An always-valid paired A/B test

Two variants `A` and `B` are observed in pairs: round `i + 1` gives the real observations
`A (i + 1)` and `B (i + 1)`, strongly adapted to a filtration `ℱ`. The paired contrasts
`A (i + 1) - B (i + 1)`, centred at a real number `Δ`, are conditionally sub-Gaussian given `ℱ i`
with variance proxy `c` (Mathlib's `ProbabilityTheory.HasCondSubgaussianMGF`). For a tuning
parameter `t > 0` and a level `α > 0`:

* `MathlibExt.Probability.Statistics.pairedContrastConfSeq c t α A B n ω`: the set of `θ` with
  `|∑_{i < n} (A (i + 1) ω - B (i + 1) ω) - n θ| ≤ t c n / 2 + log (2 / α) / t`; for `n ≥ 1` it is
  the closed interval centred at the mean contrast of the first `n` rounds with half-width
  `t c / 2 + log (2 / α) / (t n)` (`pairedContrastConfSeq_eq_Icc`).
* `pairedContrastConfSeq_coverage`: with probability at least `1 - α`, `Δ` lies in the set at
  every time simultaneously; `pairedContrastConfSeq_coverage_at`: coverage at an arbitrary random
  time.
* `pairedABTest_typeI`: when the contrasts are centred at `0`, the probability that the set ever
  excludes `0` is at most `α`; `pairedABTest_typeI_at`: the same bound at an arbitrary random
  time.
* `pairedABTest_oneSided_typeI`: the one-sided test, with boundary
  `t c n / 2 + log (1 / α) / t` for the contrast sum, has type-I error at most `α`.
* `pairedContrastConfSeq_coverage_of_mem_Icc`, `pairedABTest_typeI_of_mem_Icc`: the same
  guarantees with variance proxy `1` for observations with values in `[0, 1]` (for instance
  conversions), assuming only the conditional mean of the contrasts.
* `pairedContrastEProcess c t A B n ω = cosh (t ∑_{i < n} (A (i + 1) ω - B (i + 1) ω)) ·
  exp (-c t² n / 2)`: a test supermartingale when the contrasts are centred at `0`
  (`isTestSupermartingale_pairedContrastEProcess`), so that `(max E 1)⁻¹` evaluated at an
  arbitrary random time is a valid p-value (`pairedABTest_isValidPValue_at`).

## References

* R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring
  of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021,
  DOI 10.1287/opre.2021.2135 (the published version, four authors).
* R. Johari, L. Pekelis and D. Walsh, *Always valid inference: continuous monitoring of A/B
  tests*, arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922 (the preprint, three
  authors).
* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
  DOI 10.1214/20-AOS1991; arXiv:1810.08240v9 (2022), DOI 10.48550/arXiv.1810.08240.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability.Statistics

/-- **Paired-contrast confidence sequence.** For real observations $A_i, B_i$ indexed by
$i \ge 1$ (given as functions $\omega \mapsto A_i(\omega)$, $\omega \mapsto B_i(\omega)$), a
variance proxy $c \ge 0$, a tuning parameter $\lambda$, a level $\alpha$ and a time $n$, the set of
real numbers $\theta$ with

$$\left|\sum_{i=1}^{n} \bigl(A_i(\omega) - B_i(\omega)\bigr) - n \theta\right| \le
\frac{\lambda c n}{2} + \frac{\log(2/\alpha)}{\lambda}.$$

Here $\log$ is the real logarithm, with $\log x = \log |x|$ and $\log 0 = 0$, and division by
$0$ gives $0$.

This set stands for the confidence set at time $n$ of a confidence sequence for the mean
contrast: the set $\mathrm{CI}_t$ of Howard et al. and the always-valid confidence interval of
Johari, Pekelis and Walsh. It is built from the linear boundary of Howard et al., not from the
mixture likelihood ratios of Johari, Pekelis and Walsh.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 1, equation (1.1), p. 1055 (defines a $(1-\alpha)$-confidence sequence $(\mathrm{CI}_t)$ by
$P(\forall t \ge 1 : \theta_t \in \mathrm{CI}_t) \ge 1 - \alpha$), and Section 2, Lemma 1,
equation (2.5), p. 1061 (states the linear boundary); the source does not state this paired-contrast
set.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid
confidence intervals by coverage at every stopping time), and, in its HTML rendering
https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (thresholds a mixture
likelihood ratio for observations arriving in pairs); the source does not state this set. -/
noncomputable def pairedContrastConfSeq {Ω : Type*} (c : ℝ≥0) (t α : ℝ) (A B : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  {θ | |∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω) - n * θ|
    ≤ t * c * n / 2 + log (2 / α) / t}

/-- **The paired-contrast confidence sequence is an interval.** For real observations
$A_i, B_i$ ($i \ge 1$), a variance proxy $c \ge 0$, a tuning parameter $\lambda > 0$, a level
$\alpha$ and a time $n \ge 1$, the paired-contrast confidence set at time $n$ is the closed
interval

$$\left[\hat\Delta_n - \frac{\lambda c}{2} - \frac{\log(2/\alpha)}{\lambda n},\quad
\hat\Delta_n + \frac{\lambda c}{2} + \frac{\log(2/\alpha)}{\lambda n}\right],
\qquad \hat\Delta_n = \frac{1}{n} \sum_{i=1}^{n} \bigl(A_i(\omega) - B_i(\omega)\bigr).$$

Here $\log$ is the real logarithm, with $\log x = \log |x|$ and $\log 0 = 0$.

Source: derived here. -/
theorem pairedContrastConfSeq_eq_Icc {Ω : Type*} (c : ℝ≥0) {t : ℝ} (ht : 0 < t) (α : ℝ)
    (A B : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    pairedContrastConfSeq c t α A B n ω =
      Set.Icc ((∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)) / n
          - (t * c / 2 + log (2 / α) / (t * n)))
        ((∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)) / n
          + (t * c / 2 + log (2 / α) / (t * n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  ext θ
  set S := ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)
  set R := t * c / 2 + log (2 / α) / (t * n)
  have hR : t * c * n / 2 + log (2 / α) / t = n * R := by
    simp only [R]
    field_simp
  simp only [pairedContrastConfSeq, Set.mem_ofPred_eq, Set.mem_Icc, abs_le, hR]
  have hlo : S / n - R ≤ θ ↔ S - n * θ ≤ n * R := by
    rw [sub_le_iff_le_add, div_le_iff₀ hn0]
    constructor <;> intro h <;> nlinarith
  have hhi : θ ≤ S / n + R ↔ -(n * R) ≤ S - n * θ := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hn0]
    constructor <;> intro h <;> nlinarith
  rw [hlo, hhi]
  tauto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {A B : ℕ → Ω → ℝ} {c : ℝ≥0}

/-- **The paired-contrast confidence sequence misses the mean contrast with probability at most
$\alpha$.** Let $(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space
with a probability measure $P$, and let real random variables $A_n, B_n$ be strongly
$\mathcal F_n$-measurable, where round $i + 1$ gives the paired observations $A_{i+1}$ and
$B_{i+1}$. Let $\Delta$ be a real number such that for every $i$ the centred contrast
$A_{i+1} - B_{i+1} - \Delta$ is conditionally sub-Gaussian given $\mathcal F_i$ with variance
proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then the probability that, at
some time $n \in \mathbb N$, $\Delta$ is not in the paired-contrast confidence set, that is

$$\left|\sum_{i=1}^{n} (A_i - B_i) - n \Delta\right| > \frac{\lambda c n}{2} +
\frac{\log(2/\alpha)}{\lambda},$$

is at most $\alpha$. The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061 (states the one-sided linear boundary for sub-$\psi$
processes, and in Section 2 that upper and lower bounds combine by a union bound into a two-sided
one, p. 1059); the source does not state this paired-contrast bound.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid
confidence intervals by coverage at every stopping time); the source does not state this
sub-Gaussian paired-contrast bound. -/
theorem measureReal_exists_not_mem_pairedContrastConfSeq_le
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B) {Δ : ℝ}
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n, Δ ∉ pairedContrastConfSeq c t α A B n ω} ≤ α := by
  have hX : StronglyAdapted ℱ (fun i ω ↦ A i ω - B i ω - Δ) := fun i ↦
    ((hA i).sub (hB i)).sub stronglyMeasurable_const
  have h := measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF
    (X := fun i ω ↦ A i ω - B i ω - Δ) hX hsubG ht hα
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simp only [pairedContrastConfSeq, Set.mem_ofPred_eq, not_le] at hn
  have hsum : ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω - Δ)
      = ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω) - n * Δ := by
    simp [Finset.sum_sub_distrib]
  rw [hsum]
  exact hn.le

/-- **Anytime-valid coverage of the paired-contrast confidence sequence.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$. Two variants are observed in pairs: real random variables $A_0, A_1, \dots$ and
$B_0, B_1, \dots$, each $A_n$ and $B_n$ strongly $\mathcal F_n$-measurable, where round $i + 1$
gives $A_{i+1}$ and $B_{i+1}$. Let $\Delta$ be a real number (the difference of means of the two
variants in the source) such that for every $i$ the centred contrast
$A_{i+1} - B_{i+1} - \Delta$ is conditionally sub-Gaussian given $\mathcal F_i$ with variance
proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{c s^2 / 2}$
almost surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then, with
probability at least $1 - \alpha$, $\Delta$ lies in the paired-contrast confidence set at every
time $n \in \mathbb N$ simultaneously, the set of $\theta$ with

$$\left|\sum_{i=1}^{n} (A_i - B_i) - n \theta\right| \le \frac{\lambda c n}{2} +
\frac{\log(2/\alpha)}{\lambda}.$$

The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid
confidence intervals by coverage at every stopping time), and, in its HTML rendering
https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream always-valid
p-values for observations arriving in pairs, for normal data with known common variance, and
approximately always valid for Bernoulli data); the source does not state this sub-Gaussian
paired-contrast confidence sequence.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061 (states the one-sided linear boundary for sub-$\psi$
processes, and in Section 2 that upper and lower bounds combine by a union bound into a two-sided
one, p. 1059); the source does not state this two-sided confidence sequence for paired contrasts. -/
theorem pairedContrastConfSeq_coverage
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B) {Δ : ℝ}
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ n, Δ ∈ pairedContrastConfSeq c t α A B n ω} := by
  set E := {ω | ∀ n, Δ ∈ pairedContrastConfSeq c t α A B n ω}
  have hcompl : Eᶜ = {ω | ∃ n, Δ ∉ pairedContrastConfSeq c t α A B n ω} := by
    ext ω
    simp [E]
  have h := measureReal_exists_not_mem_pairedContrastConfSeq_le hA hB hsubG ht hα
  rw [← hcompl] at h
  have hu : μ.real (E ∪ Eᶜ) ≤ μ.real E + μ.real Eᶜ := measureReal_union_le _ _
  rw [Set.union_compl_self, probReal_univ] at hu
  linarith

/-- **Paired-contrast coverage at an arbitrary random time.** Let $(\mathcal F_n)_{n \in \mathbb N}$
be a filtration on a standard Borel space with a probability measure $P$, and let real random
variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable. Let $\Delta$ be a real number such
that for every $i$ the centred contrast $A_{i+1} - B_{i+1} - \Delta$ is conditionally
sub-Gaussian given $\mathcal F_i$ with variance proxy $c \ge 0$:
$e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{c s^2 / 2}$
almost surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then for every function
$T$ from the sample space to $\mathbb N$, measurable or not and not necessarily a stopping time,
$\Delta$ lies in the paired-contrast confidence set at time $T$ with probability at least
$1 - \alpha$; for a set that is not measurable, its probability is Mathlib's outer measure.
The time $T$ takes finite values only; a time that may be infinite is not covered by this
statement.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15 (defines always-valid
confidence intervals by coverage at every stopping time); the source does not state the sub-Gaussian
paired-contrast case. -/
theorem pairedContrastConfSeq_coverage_at
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B) {Δ : ℝ}
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    1 - α ≤ μ.real {ω | Δ ∈ pairedContrastConfSeq c t α A B (T ω) ω} :=
  (pairedContrastConfSeq_coverage hA hB hsubG ht hα).trans
    (measureReal_mono fun _ hω ↦ hω _)

/-- **Type-I error of the always-valid paired A/B test.** Let $(\mathcal F_n)_{n \in \mathbb N}$
be a filtration on a standard Borel space with a probability measure $P$. Two variants are
observed in pairs: real random variables $A_0, A_1, \dots$ and $B_0, B_1, \dots$, each $A_n$ and
$B_n$ strongly $\mathcal F_n$-measurable, where round $i + 1$ gives $A_{i+1}$ and $B_{i+1}$.
Suppose the null hypothesis that for every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally
sub-Gaussian given $\mathcal F_i$ with variance proxy $c \ge 0$:
$e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. The test rejects at time
$n$ when $0$ is not in the paired-contrast confidence set at time $n$, that is when

$$\left|\sum_{i=1}^{n} (A_i - B_i)\right| > \frac{\lambda c n}{2} +
\frac{\log(2/\alpha)}{\lambda}.$$

Then the probability that the test rejects at some time $n \in \mathbb N$ is at most $\alpha$.
The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Section 3, p. 11 (defines a sequential test by type-I error
at most $\alpha$ for decision rules with a possibly infinite stopping time) and, in its HTML
rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream
always-valid p-values for observations arriving in pairs, for normal data with known common
variance, and approximately always valid for Bernoulli data); the source does not state this
sub-Gaussian paired-contrast test.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061 (states the one-sided linear boundary for sub-$\psi$
processes, and in Section 2 that upper and lower bounds combine by a union bound into a two-sided
one, p. 1059); the source does not state this two-sided paired-contrast test. -/
theorem pairedABTest_typeI
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n, (0 : ℝ) ∉ pairedContrastConfSeq c t α A B n ω} ≤ α :=
  measureReal_exists_not_mem_pairedContrastConfSeq_le hA hB (Δ := 0)
    (by simpa only [sub_zero] using hsubG) ht hα

/-- **Type-I error of the always-valid paired A/B test at an arbitrary random time.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable.
Suppose the null hypothesis that for every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally
sub-Gaussian given $\mathcal F_i$ with variance proxy $c \ge 0$:
$e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Let $\lambda > 0$ and $\alpha > 0$. Then for every function $T$ from
the sample space to $\mathbb N$, measurable or not and not necessarily a stopping time, the
probability that $0$ is not in the paired-contrast confidence set at time $T$ is at most
$\alpha$; for a set that is not measurable, its probability is Mathlib's outer measure.
The time $T$ takes finite values only; a time that may be infinite is not covered by this
statement.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Section 3, p. 11 (type-I error of sequential tests with a
possibly infinite stopping time) and, in its HTML rendering https://arxiv.org/html/1512.04922, which
has no page numbers, Section 6.1 (two-stream always-valid p-values for observations arriving in
pairs, for normal data with known common variance, and approximately always valid for Bernoulli
data); the source does not state this sub-Gaussian paired-contrast test. -/
theorem pairedABTest_typeI_at
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    μ.real {ω | (0 : ℝ) ∉ pairedContrastConfSeq c t α A B (T ω) ω} ≤ α := by
  refine le_trans (measureReal_mono ?_) (pairedABTest_typeI hA hB hsubG ht hα)
  intro ω hω
  exact ⟨T ω, hω⟩

/-- **One-sided always-valid paired A/B test.** Let $(\mathcal F_n)_{n \in \mathbb N}$ be a
filtration on a standard Borel space with a probability measure $P$. Two variants are observed in
pairs: real random variables $A_0, A_1, \dots$ and $B_0, B_1, \dots$, each $A_n$ and $B_n$ strongly
$\mathcal F_n$-measurable, where round $i + 1$ gives $A_{i+1}$ and $B_{i+1}$. Suppose the null
hypothesis that for every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1})}$ is
integrable and $\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le
e^{c s^2 / 2}$ almost surely, for every real $s$. Let $\lambda > 0$ and
$\alpha > 0$. Then the probability that, at some time $n \in \mathbb N$,

$$\sum_{i=1}^{n} (A_i - B_i) \ge \frac{\lambda c n}{2} + \frac{\log(1/\alpha)}{\lambda}$$

is at most $\alpha$. The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Section 3, p. 11 (defines a sequential test by type-I error
at most $\alpha$ for decision rules with a possibly infinite stopping time) and, in its HTML
rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream
always-valid p-values for observations arriving in pairs, for normal data with known common
variance, and approximately always valid for Bernoulli data); the source does not state this
sub-Gaussian one-sided paired-contrast test.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061 (states the linear boundary
$\log(l_0/\alpha)/\lambda + \psi(\lambda) v/\lambda$ for sub-$\psi$ processes); here
$\psi(\lambda) = \lambda^2/2$, $l_0 = 1$ and $V_t = c t$. -/
theorem pairedABTest_oneSided_typeI
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (1 / α) / t
      ≤ ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)} ≤ α :=
  measureReal_exists_le_sum_of_hasCondSubgaussianMGF (X := fun i ω ↦ A i ω - B i ω)
    (fun i ↦ (hA i).sub (hB i)) hsubG ht hα

/-- **Bounded paired contrasts are conditionally sub-Gaussian with variance proxy $1$.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable.
Suppose that for every $i$, $A_{i+1}$ and $B_{i+1}$ take values in $[0, 1]$ almost surely, and
that $\mathbb E[A_{i+1} - B_{i+1} \mid \mathcal F_i] = \Delta$ almost surely for a real number
$\Delta$. Then for every $i$ the centred contrast $A_{i+1} - B_{i+1} - \Delta$ is conditionally
sub-Gaussian given $\mathcal F_i$ with variance proxy $1$:
$e^{s (A_{i+1} - B_{i+1} - \Delta)}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1} - \Delta)} \mid \mathcal F_i] \le e^{s^2 / 2}$ almost
surely, for every real $s$.

Source: derived here. -/
theorem hasCondSubgaussianMGF_pairedContrast_of_mem_Icc
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1) {Δ : ℝ}
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] fun _ ↦ Δ) (i : ℕ) :
    HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ) 1 μ := by
  have hmeasD : StronglyMeasurable (fun ω ↦ A (i + 1) ω - B (i + 1) ω) :=
    ((hA (i + 1)).mono (ℱ.le _)).sub ((hB (i + 1)).mono (ℱ.le _))
  have hbD : ∀ᵐ ω ∂μ, A (i + 1) ω - B (i + 1) ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hA01 i, hB01 i] with ω ha hb
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    constructor <;> linarith
  have hintD : Integrable (fun ω ↦ A (i + 1) ω - B (i + 1) ω) μ :=
    Integrable.of_mem_Icc (-1) 1 hmeasD.aemeasurable hbD
  have hb' : ∀ᵐ ω ∂μ, A (i + 1) ω - B (i + 1) ω - Δ ∈ Set.Icc (-1 - Δ) (1 - Δ) := by
    filter_upwards [hbD] with ω h
    obtain ⟨h0, h1⟩ := h
    constructor <;> linarith
  have hc : μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ | ℱ i] =ᵐ[μ] 0 := by
    have hfun : (fun ω ↦ A (i + 1) ω - B (i + 1) ω - Δ)
        = (fun ω ↦ A (i + 1) ω - B (i + 1) ω) - fun _ ↦ Δ := rfl
    rw [hfun]
    filter_upwards [condExp_sub hintD (integrable_const Δ) (ℱ i), hmean i] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, condExp_const (ℱ.le i) Δ]
    simp
  have h := hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i)
    (hmeasD.sub stronglyMeasurable_const).aemeasurable hb' hc
  have hc1 : (‖(1 - Δ) - (-1 - Δ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    have h2 : (1 - Δ) - (-1 - Δ) = (2 : ℝ) := by ring
    rw [h2]
    apply NNReal.eq
    simp
  rwa [hc1] at h

/-- **Anytime-valid coverage for paired observations in $[0, 1]$.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable, where
round $i + 1$ gives the paired observations $A_{i+1}$ and $B_{i+1}$. Suppose that for every $i$,
$A_{i+1}$ and $B_{i+1}$ take values in $[0, 1]$ almost surely, and that
$\mathbb E[A_{i+1} - B_{i+1} \mid \mathcal F_i] = \Delta$ almost surely for a real number
$\Delta$. Let $\lambda > 0$ and $\alpha > 0$. Then, with probability at least $1 - \alpha$,
$\Delta$ lies at every time $n \in \mathbb N$ simultaneously in the paired-contrast confidence
set with variance proxy $1$, the set of $\theta$ with

$$\left|\sum_{i=1}^{n} (A_i - B_i) - n \theta\right| \le \frac{\lambda n}{2} +
\frac{\log(2/\alpha)}{\lambda}.$$

The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 2, equation (6), p. 15, and, in its HTML rendering
https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (two-stream always-valid
p-values for observations arriving in pairs, for normal data with known common variance, and
approximately always valid for Bernoulli data); the source does not state this confidence sequence.
-/
theorem pairedContrastConfSeq_coverage_of_mem_Icc
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1) {Δ : ℝ}
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] fun _ ↦ Δ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ n, Δ ∈ pairedContrastConfSeq 1 t α A B n ω} :=
  pairedContrastConfSeq_coverage hA hB
    (hasCondSubgaussianMGF_pairedContrast_of_mem_Icc hA hB hA01 hB01 hmean) ht hα

/-- **Type-I error of the always-valid paired A/B test for observations in $[0, 1]$.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable, where
round $i + 1$ gives the paired observations $A_{i+1}$ and $B_{i+1}$. Suppose that for every $i$,
$A_{i+1}$ and $B_{i+1}$ take values in $[0, 1]$ almost surely, and the null hypothesis
$\mathbb E[A_{i+1} - B_{i+1} \mid \mathcal F_i] = 0$ almost surely. Let $\lambda > 0$ and
$\alpha > 0$. Then the probability that, at some time $n \in \mathbb N$,

$$\left|\sum_{i=1}^{n} (A_i - B_i)\right| > \frac{\lambda n}{2} +
\frac{\log(2/\alpha)}{\lambda},$$

that is that $0$ is not in the paired-contrast confidence set with variance proxy $1$, is at most
$\alpha$. The variables $A_0$ and $B_0$ play no role beyond their measurability.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Section 3, p. 11 (type-I error of sequential tests) and, in
its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers, Section 6.1 (an
approximately always-valid test of equality of two Bernoulli parameters with observations arriving
in pairs); the source does not state this test. -/
theorem pairedABTest_typeI_of_mem_Icc
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] 0)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n, (0 : ℝ) ∉ pairedContrastConfSeq 1 t α A B n ω} ≤ α :=
  measureReal_exists_not_mem_pairedContrastConfSeq_le hA hB
    (hasCondSubgaussianMGF_pairedContrast_of_mem_Icc hA hB hA01 hB01 (Δ := 0) hmean) ht hα

/-- **Two-sided paired-contrast e-process.** For real observations $A_i, B_i$ ($i \ge 1$), a
variance proxy $c \ge 0$, a real tuning parameter $\lambda$ and a time $n$,

$$E_n(\omega) = \cosh\left(\lambda \sum_{i=1}^{n} \bigl(A_i(\omega) - B_i(\omega)\bigr)\right)
\exp\left(-\frac{c \lambda^2 n}{2}\right).$$

This process stands for the evidence process of an always-valid paired test in the sense of
Johari, Pekelis and Walsh; it is not their mixture likelihood ratio.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 1, equation (3), p. 13 (defines always-valid
p-values), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page numbers,
Section 6.1 (thresholds a mixture likelihood ratio for observations arriving in pairs); the source
does not state this process. -/
noncomputable def pairedContrastEProcess {Ω : Type*} (c : ℝ≥0) (t : ℝ) (A B : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  cosh (t * ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)) * exp (-(c * t ^ 2 * n / 2))

/-- **The paired-contrast e-process is a test supermartingale under the null.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let real random variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable.
Suppose that for every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally sub-Gaussian given
$\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Then for every real $\lambda$ the two-sided paired-contrast
e-process

$$E_n = \cosh\left(\lambda \sum_{i=1}^{n} (A_i - B_i)\right) \exp\left(-\frac{c \lambda^2 n}{2}
\right)$$

is a test supermartingale: a nonnegative supermartingale with respect to $(\mathcal F_n)$ with
$\mathbb E[E_0] \le 1$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, the paragraph after Definition 1, p. 1059 (states that
$\exp\{\lambda S_t - \psi(\lambda) V_t\}$ is a supermartingale for every real $\lambda$ under a
conditional bound on the moment-generating function of the centred increments); the source does not
state this two-sided process. -/
theorem isTestSupermartingale_pairedContrastEProcess
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω) c μ) (t : ℝ) :
    MultipleTesting.IsTestSupermartingale μ ℱ (pairedContrastEProcess c t A B) := by
  have hX : StronglyAdapted ℱ (fun i ω ↦ A i ω - B i ω) := fun i ↦ (hA i).sub (hB i)
  have hplus := supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF
    (X := fun i ω ↦ A i ω - B i ω) hX hsubG t
  have hminus := supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF
    (X := fun i ω ↦ A i ω - B i ω) hX hsubG (-t)
  have hsum := (hplus.add hminus).smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have heq : pairedContrastEProcess c t A B = (1 / 2 : ℝ) •
      ((fun n ω ↦ exp (t * ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)
          - c * t ^ 2 * n / 2))
        + fun n ω ↦ exp (-t * ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)
          - c * (-t) ^ 2 * n / 2)) := by
    funext n ω
    simp only [pairedContrastEProcess, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    set S := ∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)
    have e1 : exp (t * S - c * t ^ 2 * n / 2) = exp (t * S) * exp (-(c * t ^ 2 * n / 2)) := by
      rw [← exp_add]
      ring_nf
    have e2 : exp (-t * S - c * (-t) ^ 2 * n / 2)
        = exp (-(t * S)) * exp (-(c * t ^ 2 * n / 2)) := by
      rw [← exp_add]
      ring_nf
    rw [e1, e2, cosh_eq]
    ring
  refine ⟨?_, fun n ω ↦ ?_, ?_⟩
  · rw [heq]
    exact hsum
  · exact mul_nonneg (cosh_pos _).le (exp_pos _).le
  · simp [pairedContrastEProcess]

/-- **Always-valid p-value for the paired A/B test.** Let $(\mathcal F_n)_{n \in \mathbb N}$ be a
filtration on a standard Borel space with a probability measure $P$, and let real random
variables $A_n, B_n$ be strongly $\mathcal F_n$-measurable. Suppose the null hypothesis that for
every $i$ the contrast $A_{i+1} - B_{i+1}$ is conditionally sub-Gaussian given $\mathcal F_i$
with variance proxy $c \ge 0$: $e^{s (A_{i+1} - B_{i+1})}$ is integrable and
$\mathbb E[e^{s (A_{i+1} - B_{i+1})} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost
surely, for every real $s$. Fix a real $\lambda$, let $E_n$ be the two-sided
paired-contrast e-process

$$E_n = \cosh\left(\lambda \sum_{i=1}^{n} (A_i - B_i)\right) \exp\left(-\frac{c \lambda^2 n}{2}
\right),$$

and let $T$ be any function from the sample space to $\mathbb N$, measurable or not and not
necessarily a stopping time. Then $p = 1 / \max(E_T, 1)$ is a valid p-value: for every
$s \in [0, 1]$, $P(p \le s) \le s$, where the probability of a set that is not measurable is
Mathlib's outer measure.
The time $T$ takes finite values only; a time that may be infinite is not covered by this
statement.

Source: R. Johari, P. Koomen, L. Pekelis and D. Walsh, *Always valid inference: continuous
monitoring of A/B tests*, Oper. Res. 70(3), 1806–1821, published online 10 August 2021, DOI
10.1287/opre.2021.2135; locators from the three-author preprint R. Johari, L. Pekelis and D. Walsh,
arXiv:1512.04922v3 (2019), DOI 10.48550/arXiv.1512.04922, read in its PDF
http://arxiv.org/pdf/1512.04922v3.pdf, Definition 1, equation (3), p. 13 (defines always-valid
p-values by $P_{\theta_0}(p_T \le s) \le s$ for every $s \in [0, 1]$ and every possibly infinite
stopping time $T$), and, in its HTML rendering https://arxiv.org/html/1512.04922, which has no page
numbers, Section 6.1 (two-stream always-valid p-values for observations arriving in pairs, for
normal data with known common variance, and approximately always valid for Bernoulli data); the
source does not state this sub-Gaussian paired-contrast p-value. -/
theorem pairedABTest_isValidPValue_at
    (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω ↦ A (i + 1) ω - B (i + 1) ω) c μ) (t : ℝ) (T : Ω → ℕ) :
    MultipleTesting.IsValidPValue μ
      (fun ω ↦ (max (pairedContrastEProcess c t A B (T ω) ω) 1)⁻¹) :=
  (isTestSupermartingale_pairedContrastEProcess hA hB hsubG t).isEProcess.isValidPValue_at T

end MathlibExt.Probability.Statistics
