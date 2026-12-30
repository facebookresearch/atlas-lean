/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import Mathlib.Probability.Independence.Integration
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.DonskerVaradhan
import MathlibExt.InformationTheory.Pinsker

/-!
# The least divergence to a law on the unit interval with a larger mean

Rewards lie in $[0, 1]$ and have the law $\nu$. How far, in relative entropy, is $\nu$ from the
nearest law on $[0, 1]$ whose mean is at least $\mu$? This number $K(\nu, \mu)$ is an infimum over
all laws on $[0, 1]$; for a law with finite support it is computed here as a supremum over one real
number $\lambda$.

* `lawsAbove`: the probability laws on $[0, 1]$ with mean at least $\mu$.
* `kInf`: $K(\nu, \mu)$, the infimum of the relative entropy $\mathrm{KL}(\nu \,\|\, \nu')$ over
  these laws $\nu'$, in $[0, \infty]$.
* `minimizingLaw`: the law $\nu_\lambda$, which reweights $\nu$ by $1/(1 - \lambda(x - \mu))$ and
  puts the missing mass at the point $1$.
* `ofReal_integral_log_le_kInf`: for every probability law $\nu$ on $[0, 1]$, every real $\mu$ and
  every $0 \le \lambda < 1/(1 - \mu)$, the integral $\int \log(1 - \lambda(x - \mu))\,d\nu(x)$ is at
  most $K(\nu, \mu)$.
* `kInf_eq_iSup`: for a probability law $\nu$ concentrated on a finite subset of $[0, 1]$ and $\mu <
  1$, $K(\nu, \mu)$ is finite and is the least upper bound of these integrals over $0 \le \lambda <
  1/(1 - \mu)$. It is the integral at some $\lambda^* \in [0, 1/(1 - \mu)]$: at $\lambda^* = 0$ when
  the mean of $\nu$ is at least $\mu$, and otherwise at a $\lambda^*$ inside the range with $\int
  (x - \mu)/(1 - \lambda^*(x - \mu))\,d\nu(x) = 0$ or at the end point $1/(1 - \mu)$, the end point
  only when $\nu(\{1\}) = 0$. The law $\nu_{\lambda^*}$ is a law on $[0, 1]$ with mean at least
  $\mu$ and attains the infimum.
* `binaryRelativeEntropy_le_kInf`: for a probability law $\nu$ on $[0, 1]$ with mean
  $m \le \mu < 1$, $K(\nu, \mu)$ is at least the binary relative entropy $\mathrm{kl}(m, \mu)$ and
  at least $2(\mu - m)^2$, and the law on $\{0, 1\}$ with mean $m$ has $K = \mathrm{kl}(m, \mu)$.
* `kInf_eq_zero_iff`: for a probability law $\nu$ on $[0, 1]$ and $\mu < 1$, $K(\nu, \mu) = 0$
  exactly when the mean of $\nu$ is at least $\mu$.
* `monotone_kInf`: $K(\nu, \mu)$ does not decrease in $\mu$.
* `measureReal_le_exp`: for independent random variables $X_1, \dots, X_n$ in $[0, 1]$ whose means
  are at least $\mu$, every $0 \le \lambda < 1/(1 - \mu)$ and every real $u$, the probability that
  $\frac1n \sum_i \log(1 - \lambda(X_i - \mu)) \ge u$ is at most $e^{-nu}$.

**Reading.** For a law with finite support in $[0, 1]$, the infimum over all laws on $[0, 1]$ is a
supremum over one number $\lambda \in [0, 1/(1 - \mu))$, and a nearest law is $\nu$ reweighted, with
additional mass only at the point $1$. Under every law on $[0, 1]$ with mean at least $\mu$ and for
every $0 \le \lambda < 1/(1 - \mu)$, the average of $\log(1 - \lambda(X_i - \mu))$ over $n$
independent draws is at least $u$ with probability at most $e^{-nu}$. For a mean $m \le \mu < 1$ the
binary relative entropy $\mathrm{kl}(m, \mu)$ is a lower bound, equal to $K$ for laws on $\{0, 1\}$;
for the point mass at $1/2$ and $\mu = 3/4$, $K = \log 2$, reached at the end point $\lambda = 4$,
while $\mathrm{kl}(1/2, 3/4) = \frac12 \log \frac43$ (tests).

Not claimed: the supremum formula and the attainment for laws without finite support, or any
statement on bandit algorithms.

## References

* A. N. Burnetas and M. N. Katehakis, *Optimal adaptive policies for sequential allocation
  problems*, Advances in Applied Mathematics 17 (1996).
* J. Honda and A. Takemura, *An asymptotically optimal bandit algorithm for bounded support models*,
  Conference on Learning Theory (COLT), 2010.
* O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence
  bounds for optimal sequential allocation*, The Annals of Statistics 41 (2013).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Theorem 7.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace MathlibExt.InformationTheory.LeastDivergenceAboveMean

/-- **The probability laws on $[0, 1]$ with mean at least $\mu$.** For a real number $\mu$, the set
of the probability measures $\nu'$ on $\mathbb{R}$ with $\nu'(\mathbb{R} \setminus [0, 1]) = 0$ and
$\int x \, d\nu'(x) \ge \mu$.

Source: the competitors in the least divergence of A. N. Burnetas and M. N. Katehakis, *Optimal
adaptive policies for sequential allocation problems*, Advances in Applied Mathematics 17 (1996),
for the laws on $[0, 1]$ as in J. Honda and A. Takemura, *An asymptotically optimal bandit algorithm
for bounded support models*, Conference on Learning Theory (COLT), 2010, with a mean at least $\mu$
in place of a mean larger than $\mu$; introduced here as notation. -/
def lawsAbove (μ : ℝ) : Set (Measure ℝ) :=
  {ν' | IsProbabilityMeasure ν' ∧ ν' (Icc 0 1)ᶜ = 0 ∧ μ ≤ ∫ x, x ∂ν'}

/-- **The least relative entropy from a measure to a probability law on $[0, 1]$ with mean at least
$\mu$.** For a measure $\nu$ on $\mathbb{R}$ and a real number $\mu$,
$$K(\nu, \mu) = \inf \Big\{ \mathrm{KL}(\nu \,\|\, \nu') : \nu' \text{ a probability law on }
[0, 1],\ \int x \, d\nu'(x) \ge \mu \Big\} \in [0, \infty],$$
where $\mathrm{KL}(\nu \,\|\, \nu') \in [0, \infty]$ is the relative entropy (Kullback–Leibler
divergence); the infimum of the empty set is $\infty$.

Source: the least divergence of A. N. Burnetas and M. N. Katehakis, *Optimal adaptive policies for
sequential allocation problems*, Advances in Applied Mathematics 17 (1996), for the laws on $[0, 1]$
as in J. Honda and A. Takemura, *An asymptotically optimal bandit algorithm for bounded support
models*, Conference on Learning Theory (COLT), 2010, with a mean at least $\mu$ in place of a mean
larger than $\mu$. -/
noncomputable def kInf (ν : Measure ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ⨅ ν' ∈ lawsAbove μ, klDiv ν ν'

/-- **A measure reweighted by $1/(1 - \lambda(x - \mu))$, with the missing mass at $1$.** For a
measure $\nu$ on $\mathbb{R}$ and real numbers $\mu$ and $\lambda$, the measure
$$\nu_\lambda(dx) = h(x)^+\,\nu(dx) + \Big(1 - \int h \, d\nu\Big)^+ \delta_1(dx), \qquad
h(x) = \frac{1}{1 - \lambda(x - \mu)},$$
where $\delta_1$ is the point mass at $1$ and $a^+ = \max(a, 0)$, with the conventions $1/0 = 0$ and
$\int h \, d\nu = 0$ when $h$ is not integrable.

Source: the form of the law that attains the least divergence for laws on $[0, 1]$, in substance in
J. Honda and A. Takemura, *An asymptotically optimal bandit algorithm for bounded support models*,
Conference on Learning Theory (COLT), 2010. -/
noncomputable def minimizingLaw (ν : Measure ℝ) (μ l : ℝ) : Measure ℝ :=
  ν.withDensity (fun x ↦ ENNReal.ofReal ((1 - l * (x - μ))⁻¹)) +
    ENNReal.ofReal (1 - ∫ x, (1 - l * (x - μ))⁻¹ ∂ν) • Measure.dirac 1

/-! ### Elementary bounds -/

-- `l < 1 / (1 - μ)` with `0 ≤ l` forces `μ < 1` and gives `l (1 - μ) < 1`.
private theorem mul_one_sub_lt {μ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < (1 - μ)⁻¹) :
    0 < 1 - μ ∧ l * (1 - μ) < 1 := by
  have hpos : 0 < (1 - μ)⁻¹ := lt_of_le_of_lt hl0 hl1
  have hμ : 0 < 1 - μ := inv_pos.1 hpos
  refine ⟨hμ, ?_⟩
  have := mul_lt_mul_of_pos_right hl1 hμ
  rwa [inv_mul_cancel₀ hμ.ne'] at this

-- For `x ∈ [0, 1]` and `0 ≤ l < 1 / (1 - μ)`, the number `1 - l (x - μ)` is positive.
private theorem one_sub_mul_pos {x μ l : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hl0 : 0 ≤ l)
    (hl1 : l < (1 - μ)⁻¹) : 0 < 1 - l * (x - μ) := by
  obtain ⟨hμ, h1⟩ := mul_one_sub_lt hl0 hl1
  rcases le_or_gt x μ with h | h
  · nlinarith
  · nlinarith [hx.2]

-- For `x < 1`, `μ < 1` and `0 ≤ l ≤ 1 / (1 - μ)`, the number `1 - l (x - μ)` is positive.
private theorem one_sub_mul_pos_of_lt_one {x μ l : ℝ} (hx1 : x < 1) (hμ : μ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ (1 - μ)⁻¹) : 0 < 1 - l * (x - μ) := by
  have hμ' : 0 < 1 - μ := sub_pos.2 hμ
  rcases le_or_gt x μ with h | h
  · nlinarith
  · have h2 : l * (x - μ) ≤ (1 - μ)⁻¹ * (x - μ) := mul_le_mul_of_nonneg_right hl1 (by linarith)
    have h3 : (1 - μ)⁻¹ * (x - μ) < (1 - μ)⁻¹ * (1 - μ) :=
      mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hμ')
    rw [inv_mul_cancel₀ hμ'.ne'] at h3
    linarith

-- For `x ∈ [0, 1]`, `μ < 1` and `0 ≤ l ≤ 1 / (1 - μ)`, the number `1 - l (x - μ)` is nonnegative.
private theorem one_sub_mul_nonneg {x μ l : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hμ : μ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ (1 - μ)⁻¹) : 0 ≤ 1 - l * (x - μ) := by
  have hμ' : 0 < 1 - μ := sub_pos.2 hμ
  rcases le_or_gt x μ with h | h
  · nlinarith
  · have h2 : l * (x - μ) ≤ (1 - μ)⁻¹ * (x - μ) := mul_le_mul_of_nonneg_right hl1 (by linarith)
    have h3 : (1 - μ)⁻¹ * (x - μ) ≤ (1 - μ)⁻¹ * (1 - μ) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) (inv_pos.2 hμ').le
    rw [inv_mul_cancel₀ hμ'.ne'] at h3
    linarith

-- A law concentrated on `[0, 1]` puts almost every point in `[0, 1]`.
private theorem ae_mem_Icc {ν : Measure ℝ} (hν : ν (Icc 0 1)ᶜ = 0) :
    ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 :=
  ae_iff.2 hν

-- On a finite law concentrated on `[0, 1]`, the identity is integrable.
private theorem integrable_id_of_unit {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) : Integrable (fun x : ℝ ↦ x) ν :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 1
    ((ae_mem_Icc hν).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])

-- Bounds of `log (1 - l (x - μ))` on `[0, 1]`.
private theorem abs_log_le {x μ l : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hl0 : 0 ≤ l)
    (hl1 : l < (1 - μ)⁻¹) :
    |Real.log (1 - l * (x - μ))| ≤
      |Real.log (1 - l * (1 - μ))| + |Real.log (1 - l * (0 - μ))| := by
  have h1 := one_sub_mul_pos hx hl0 hl1
  have hlo : Real.log (1 - l * (1 - μ)) ≤ Real.log (1 - l * (x - μ)) :=
    Real.log_le_log (one_sub_mul_pos ⟨zero_le_one, le_rfl⟩ hl0 hl1) (by nlinarith [hx.2])
  have hhi : Real.log (1 - l * (x - μ)) ≤ Real.log (1 - l * (0 - μ)) :=
    Real.log_le_log h1 (by nlinarith [hx.1])
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (1 - l * (1 - μ))), abs_nonneg (Real.log (1 - l * (0 - μ)))]
  · linarith [le_abs_self (Real.log (1 - l * (0 - μ))), abs_nonneg (Real.log (1 - l * (1 - μ)))]

-- On a finite law concentrated on `[0, 1]`, `log (1 - l (x - μ))` is integrable.
private theorem integrable_log_of_unit {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) {μ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < (1 - μ)⁻¹) :
    Integrable (fun x ↦ Real.log (1 - l * (x - μ))) ν :=
  Integrable.of_bound
    (show Measurable fun x : ℝ ↦ Real.log (1 - l * (x - μ)) by fun_prop).aestronglyMeasurable _
    ((ae_mem_Icc hν).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact abs_log_le hx hl0 hl1)

/-! ### The lower bound for every law -/

/-- **For every probability law $\nu$ on $[0, 1]$, every real $\mu$ and every
$0 \le \lambda < 1/(1 - \mu)$, the least relative entropy from $\nu$ to a probability law on
$[0, 1]$ with mean at least $\mu$ is at least $\int \log(1 - \lambda(x - \mu))\,d\nu(x)$.** Let
$\nu$ be a probability measure on $\mathbb{R}$ with $\nu(\mathbb{R} \setminus [0, 1]) = 0$, let
$\mu$ and $\lambda$ be real numbers with $0 \le \lambda < 1/(1 - \mu)$, and let
$K(\nu, \mu) \in [0, \infty]$ be the infimum of the relative entropy $\mathrm{KL}(\nu \,\|\, \nu')$
over the probability laws $\nu'$ on $[0, 1]$ with $\int x \, d\nu'(x) \ge \mu$. Then
$$\Big( \int \log(1 - \lambda(x - \mu)) \, d\nu(x) \Big)^+ \le K(\nu, \mu),$$
where $a^+ = \max(a, 0)$.

Source: one half of the dual formula of J. Honda and A. Takemura, *An asymptotically optimal bandit
algorithm for bounded support models*, Conference on Learning Theory (COLT), 2010. -/
theorem ofReal_integral_log_le_kInf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) {μ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < (1 - μ)⁻¹) :
    ENNReal.ofReal (∫ x, Real.log (1 - l * (x - μ)) ∂ν) ≤ kInf ν μ := by
  refine le_iInf₂ fun ν' hν' ↦ ?_
  obtain ⟨hprob, hν'01, hmean⟩ := hν'
  set c : ℝ → ℝ := fun x ↦ max 0 (min x 1) with hc
  have hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcx : ∀ x ∈ Icc (0 : ℝ) 1, c x = x := fun x hx ↦ by
    simp [hc, hx.1, hx.2]
  set f : ℝ → ℝ := fun x ↦ Real.log (1 - l * (c x - μ)) with hf
  have hfm : Measurable f := by fun_prop
  have hbound : ∀ x, |f x| ≤ |Real.log (1 - l * (1 - μ))| + |Real.log (1 - l * (0 - μ))| :=
    fun x ↦ abs_log_le (hc01 x) hl0 hl1
  have hDV := DonskerVaradhan.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ν) (ν := ν')
    hfm hbound
  have hfν : ∫ x, f x ∂ν = ∫ x, Real.log (1 - l * (x - μ)) ∂ν :=
    integral_congr_ae ((ae_mem_Icc hν).mono fun x hx ↦ by simp only [hf, hcx x hx])
  have hexp : ∫ x, Real.exp (f x) ∂ν' = 1 - l * ((∫ x, x ∂ν') - μ) := by
    have h1 : ∫ x, Real.exp (f x) ∂ν' = ∫ x, ((1 + l * μ) - l * x) ∂ν' :=
      integral_congr_ae ((ae_mem_Icc hν'01).mono fun x hx ↦ by
        simp only [hf, hcx x hx]
        rw [Real.exp_log (one_sub_mul_pos hx hl0 hl1)]
        ring)
    rw [h1, integral_sub (integrable_const _) ((integrable_id_of_unit hν'01).const_mul l),
      integral_const, integral_const_mul]
    simp
    ring
  have hexp0 : 0 ≤ ∫ x, Real.exp (f x) ∂ν' := integral_nonneg fun x ↦ (Real.exp_pos _).le
  have hexp1 : ∫ x, Real.exp (f x) ∂ν' ≤ 1 := by
    rw [hexp]; nlinarith
  have hlog : Real.log (∫ x, Real.exp (f x) ∂ν') ≤ 0 := Real.log_nonpos hexp0 hexp1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hDV
  rw [hfν]
  linarith

/-! ### Laws with finite support -/

-- A law concentrated on a finite set is the sum of its atoms.
private theorem eq_sum_dirac {ν : Measure ℝ} {s : Finset ℝ} (hνs : ν (↑s)ᶜ = 0) :
    ν = ∑ x ∈ s, ν {x} • Measure.dirac x := by
  classical
  ext A hA
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  have h1 : ν A = ν (A ∩ ↑s) := by
    rw [← measure_inter_add_sdiff A s.measurableSet]
    have : ν (A \ ↑s) = 0 := measure_mono_null (fun x hx ↦ hx.2) hνs
    rw [this, add_zero]
  have h2 : A ∩ ↑s = ↑(s.filter (· ∈ A)) := by
    ext x; simp [and_comm]
  rw [h1, h2, ← sum_measure_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

-- Integrals against a law concentrated on a finite set are finite sums.
private theorem integral_eq_sum {ν : Measure ℝ} [IsFiniteMeasure ν] {s : Finset ℝ}
    (hνs : ν (↑s)ᶜ = 0) (f : ℝ → ℝ) : ∫ x, f x ∂ν = ∑ x ∈ s, ν.real {x} * f x := by
  conv_lhs => rw [eq_sum_dirac hνs]
  rw [integral_finsetSum_measure fun x _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top ν {x})]
  simp [integral_smul_measure, integral_dirac, measureReal_def]

-- Every function is integrable against a finite law concentrated on a finite set.
private theorem integrable_of_finite {ν : Measure ℝ} [IsFiniteMeasure ν] {s : Finset ℝ}
    (hνs : ν (↑s)ᶜ = 0) (f : ℝ → ℝ) : Integrable f ν := by
  rw [eq_sum_dirac hνs]
  exact integrable_finsetSum_measure.2 fun x _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top ν {x})

-- The density of a sum of atoms.
private theorem withDensity_sum_dirac (s : Finset ℝ) (c f : ℝ → ℝ≥0∞) :
    (∑ x ∈ s, c x • Measure.dirac x).withDensity f =
      ∑ x ∈ s, (c x * f x) • Measure.dirac x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, withDensity_add_measure, ih,
      withDensity_smul_measure, dirac_withDensity, smul_smul]

-- The atoms of a probability law concentrated on a finite set sum to one.
private theorem sum_measureReal_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Finset ℝ}
    (hνs : ν (↑s)ᶜ = 0) : ∑ x ∈ s, ν.real {x} = 1 := by
  rw [sum_measureReal_singleton]
  have : ν ↑s = 1 := (prob_compl_eq_zero_iff s.measurableSet).1 hνs
  simp [measureReal_def, this]

-- The candidate law as a sum of atoms.
private theorem minimizingLaw_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {s : Finset ℝ}
    (hνs : ν (↑s)ᶜ = 0) (μ l : ℝ) :
    minimizingLaw ν μ l =
      ∑ x ∈ s, (ν {x} * ENNReal.ofReal ((1 - l * (x - μ))⁻¹)) • Measure.dirac x +
        ENNReal.ofReal (1 - ∑ x ∈ s, ν.real {x} * (1 - l * (x - μ))⁻¹) • Measure.dirac 1 := by
  rw [minimizingLaw, integral_eq_sum hνs]
  congr 1
  conv_lhs => rw [eq_sum_dirac hνs]
  exact withDensity_sum_dirac s _ _

-- Under conditions that hold at the maximizer, the reweighted law is a competitor and its
-- divergence from `ν` is the value of the dual function.
private theorem minimizingLaw_spec {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Finset ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1) (hνs : ν (↑s)ᶜ = 0) {μ l : ℝ} (hμ : μ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ (1 - μ)⁻¹)
    (hA : ∀ x ∈ s, ν {x} ≠ 0 → 0 < 1 - l * (x - μ))
    (hB : l * ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) ≤ 0)
    (hC : 0 ≤ (∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ)))) * (1 - l * (1 - μ)))
    (hD : l * ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) = 0 ∨
      1 - l * (1 - μ) ≤ 0) :
    minimizingLaw ν μ l ∈ lawsAbove μ ∧ klDiv ν (minimizingLaw ν μ l) ≠ ⊤ ∧
      (klDiv ν (minimizingLaw ν μ l)).toReal = ∫ x, Real.log (1 - l * (x - μ)) ∂ν := by
  classical
  have hν01 : ν (Icc 0 1)ᶜ = 0 :=
    measure_mono_null (show (Icc (0 : ℝ) 1)ᶜ ⊆ (↑s)ᶜ from fun x hx hxs ↦ hx (hs x hxs)) hνs
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ x ∈ s, ν.real {x} * (1 - l * (x - μ))⁻¹ := ⟨_, rfl⟩
  rw [← hψ] at hB hC hD
  have hp1 := sum_measureReal_eq_one hνs
  have hpx : ∀ x ∈ s, ν.real {x} ≠ 0 → 0 < 1 - l * (x - μ) := fun x hx h ↦
    hA x hx fun h' ↦ h (by simp [measureReal_def, h'])
  have hgnn : ∀ x ∈ s, 0 ≤ (1 - l * (x - μ))⁻¹ := fun x hx ↦
    inv_nonneg.2 (one_sub_mul_nonneg (hs x hx) hμ hl0 hl1)
  have hS : S = 1 + l * ψ := by
    have h : 1 + l * ψ =
        ∑ x ∈ s, (ν.real {x} + l * (ν.real {x} * ((x - μ) / (1 - l * (x - μ))))) := by
      rw [Finset.sum_add_distrib, hp1, ← Finset.mul_sum, hψ]
    rw [h, hSdef]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hp : ν.real {x} = 0
    · simp [hp]
    · have h := (hpx x hx hp).ne'
      field_simp
      ring
  have hT : ∑ x ∈ s, ν.real {x} * (1 - l * (x - μ))⁻¹ * x = μ * S + ψ := by
    rw [hSdef, hψ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [div_eq_mul_inv]
    ring
  have hS0 : 0 ≤ S := hSdef ▸ Finset.sum_nonneg fun x hx ↦ mul_nonneg measureReal_nonneg (hgnn x hx)
  have hS1 : S ≤ 1 := by rw [hS]; linarith
  obtain ⟨ν', hν'⟩ : ∃ ν', minimizingLaw ν μ l = ν' := ⟨_, rfl⟩
  rw [hν']
  have hrepr := minimizingLaw_eq hνs μ l
  rw [hν', ← hSdef] at hrepr
  have hc : ∀ x ∈ s, ν {x} * ENNReal.ofReal ((1 - l * (x - μ))⁻¹) =
      ENNReal.ofReal (ν.real {x} * (1 - l * (x - μ))⁻¹) := fun x _ ↦ by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  have huniv : ν' univ = 1 := by
    rw [hrepr]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hc, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx ↦ mul_nonneg measureReal_nonneg (hgnn x hx)), ← hSdef,
      ← ENNReal.ofReal_add hS0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hcompl : ν' (Icc 0 1)ᶜ = 0 := by
    have h0 : ∀ y ∈ Icc (0 : ℝ) 1, Measure.dirac y (Icc 0 1)ᶜ = 0 := fun y hy ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hy]
    rw [hrepr]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [h0 1 ⟨zero_le_one, le_rfl⟩, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun x hx ↦ by rw [h0 x (hs x hx), mul_zero]
  have hmean : ∫ x, x ∂ν' = μ + ψ * (1 - l * (1 - μ)) := by
    have hi1 : Integrable (fun x : ℝ ↦ x)
        (∑ x ∈ s, (ν {x} * ENNReal.ofReal ((1 - l * (x - μ))⁻¹)) • Measure.dirac x) :=
      integrable_finsetSum_measure.2 fun x _ ↦ (integrable_dirac (by simp)).smul_measure
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
    have hi2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 - S) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hrepr, integral_add_measure hi1 hi2, integral_finsetSum_measure fun x _ ↦
      (integrable_dirac (by simp)).smul_measure
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (by linarith)]
    have h2 : ∀ x ∈ s, (ν {x} * ENNReal.ofReal ((1 - l * (x - μ))⁻¹)).toReal * x =
        ν.real {x} * (1 - l * (x - μ))⁻¹ * x := fun x hx ↦ by
      rw [hc x hx, ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (hgnn x hx))]
    rw [Finset.sum_congr rfl h2, hT, hS]
    ring
  have hdens : ν'.withDensity (fun x ↦ ENNReal.ofReal (1 - l * (x - μ))) = ν := by
    rw [hrepr, withDensity_add_measure, withDensity_sum_dirac, withDensity_smul_measure,
      dirac_withDensity, smul_smul]
    have hlast : ENNReal.ofReal (1 - S) * ENNReal.ofReal (1 - l * (1 - μ)) = 0 := by
      rcases hD with h | h
      · rw [hS, h]; simp
      · rw [ENNReal.ofReal_of_nonpos h, mul_zero]
    rw [hlast, zero_smul, add_zero]
    conv_rhs => rw [eq_sum_dirac hνs]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    congr 1
    by_cases h0 : ν {x} = 0
    · simp [h0]
    · rw [mul_assoc, ← ENNReal.ofReal_mul (hgnn x hx), inv_mul_cancel₀ (hA x hx h0).ne',
        ENNReal.ofReal_one, mul_one]
  have : IsProbabilityMeasure ν' := ⟨huniv⟩
  have hHm : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 - l * (x - μ)) := by fun_prop
  have hac : ν ≪ ν' := by
    rw [← hdens]; exact withDensity_absolutelyContinuous _ _
  have hrn : ν.rnDeriv ν' =ᵐ[ν'] fun x ↦ ENNReal.ofReal (1 - l * (x - μ)) := by
    rw [← hdens]; exact Measure.rnDeriv_withDensity ν' hHm
  have hllr : llr ν ν' =ᵐ[ν] fun x ↦ Real.log (1 - l * (x - μ)) := by
    filter_upwards [hac.ae_le hrn, ae_mem_Icc hν01] with x hx hx01
    rw [llr, hx, ENNReal.toReal_ofReal (one_sub_mul_nonneg hx01 hμ hl0 hl1)]
  have htoReal := toReal_klDiv_of_measure_eq hac (by rw [measure_univ, huniv])
  rw [integral_congr_ae hllr] at htoReal
  have hne : klDiv ν ν' ≠ ⊤ := klDiv_ne_top hac ((integrable_of_finite hνs _).congr hllr.symm)
  refine ⟨⟨⟨huniv⟩, hcompl, ?_⟩, hne, htoReal⟩
  rw [hmean]
  linarith

-- The maximizer of the dual function exists: it is `0`, an interior zero of the derivative, or
-- the end point `1 / (1 - μ)`, the last only without mass at `1`.
private theorem exists_maximizer {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Finset ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1) (hνs : ν (↑s)ᶜ = 0) {μ : ℝ} (hμ : μ < 1) :
    ∃ l ∈ Icc 0 (1 - μ)⁻¹, (l = 0 ∧ μ ≤ ∑ x ∈ s, ν.real {x} * x) ∨
      (∑ x ∈ s, ν.real {x} * x < μ ∧ 0 < l ∧ l < (1 - μ)⁻¹ ∧
        ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) = 0) ∨
      (∑ x ∈ s, ν.real {x} * x < μ ∧ l = (1 - μ)⁻¹ ∧ ν {1} = 0 ∧
        ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) ≤ 0) := by
  classical
  have hμ' : 0 < 1 - μ := sub_pos.2 hμ
  have hΛpos : 0 < (1 - μ)⁻¹ := inv_pos.2 hμ'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun l ↦ ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) := ⟨_, rfl⟩
  have hψl : ∀ l, ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - l * (x - μ))) = ψ l := fun l ↦ by
    rw [hψ]
  simp only [hψl]
  have hp1 := sum_measureReal_eq_one hνs
  by_cases h0 : μ ≤ ∑ x ∈ s, ν.real {x} * x
  · exact ⟨0, ⟨le_rfl, hΛpos.le⟩, Or.inl ⟨rfl, h0⟩⟩
  push Not at h0
  have hψ0 : ψ 0 < 0 := by
    have : ψ 0 = ∑ x ∈ s, ν.real {x} * x - μ := by
      rw [← hψl]
      simp only [zero_mul, sub_zero, div_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp1, one_mul]
    rw [this]; linarith
  by_cases hex : ∃ l₁ ∈ Ico 0 (1 - μ)⁻¹, 0 ≤ ψ l₁
  · obtain ⟨l₁, hl₁, hψl₁⟩ := hex
    have hcont : ContinuousOn ψ (Icc 0 l₁) := by
      rw [hψ]
      refine continuousOn_finsetSum _ fun x hx ↦ ?_
      refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun l hl ↦ ?_)
      exact (one_sub_mul_pos (hs x hx) hl.1 (lt_of_le_of_lt hl.2 hl₁.2)).ne'
    obtain ⟨l, hl, hψz⟩ := intermediate_value_Icc hl₁.1 hcont ⟨hψ0.le, hψl₁⟩
    have hlne : l ≠ 0 := by rintro rfl; linarith
    exact ⟨l, ⟨hl.1, (lt_of_le_of_lt hl.2 hl₁.2).le⟩,
      Or.inr (Or.inl ⟨h0, lt_of_le_of_ne hl.1 (Ne.symm hlne), lt_of_le_of_lt hl.2 hl₁.2, hψz⟩)⟩
  push Not at hex
  have hterm : ∀ x ∈ s, ∀ l ∈ Ico 0 (1 - μ)⁻¹,
      -ν.real {x} ≤ ν.real {x} * ((x - μ) / (1 - l * (x - μ))) := by
    intro x hx l hl
    have hpos := one_sub_mul_pos (hs x hx) hl.1 hl.2
    have h1 : -1 ≤ (x - μ) / (1 - l * (x - μ)) := by
      rw [le_div_iff₀ hpos]
      rcases le_or_gt x μ with h | h
      · have : l * (x - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.1 (by linarith)
        linarith [(hs x hx).1]
      · linarith
    have := mul_le_mul_of_nonneg_left h1 (measureReal_nonneg (μ := ν) (s := {x}))
    linarith
  have h1 : ν {1} = 0 := by
    by_contra h1
    have h1s : (1 : ℝ) ∈ s := by
      by_contra h
      exact h1 (measure_mono_null (show ({1} : Set ℝ) ⊆ (↑s)ᶜ by simpa using h) hνs)
    have hp₁ : 0 < ν.real {1} := by
      rw [measureReal_def]; exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ν.real {1} * (1 - μ)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := hδ ▸ lt_min one_pos (mul_pos hp₁ hμ')
    have hδ1 : δ ≤ 1 := hδ ▸ min_le_left _ _
    have hδ2 : δ ≤ ν.real {1} * (1 - μ) := hδ ▸ min_le_right _ _
    have hl0 : 0 ≤ (1 - δ) * (1 - μ)⁻¹ := mul_nonneg (by linarith) hΛpos.le
    have hlΛ : (1 - δ) * (1 - μ)⁻¹ < (1 - μ)⁻¹ := by
      have := mul_lt_mul_of_pos_right (show 1 - δ < 1 by linarith) hΛpos
      linarith
    have hh1 : 1 - (1 - δ) * (1 - μ)⁻¹ * (1 - 1 * μ) = δ := by
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hμ'.ne']; ring
    have hψneg := hex _ ⟨hl0, hlΛ⟩
    rw [← hψl, ← Finset.add_sum_erase s _ h1s] at hψneg
    have hrest : -(∑ x ∈ s.erase 1, ν.real {x}) ≤ ∑ x ∈ s.erase 1,
        ν.real {x} * ((x - μ) / (1 - (1 - δ) * (1 - μ)⁻¹ * (x - μ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun x hx ↦
        hterm x (Finset.mem_of_mem_erase hx) _ ⟨hl0, hlΛ⟩
    have hrest1 : ∑ x ∈ s.erase 1, ν.real {x} ≤ 1 := by
      rw [← hp1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ measureReal_nonneg
    have hfirst : 1 ≤ ν.real {1} * ((1 - μ) / (1 - (1 - δ) * (1 - μ)⁻¹ * (1 - μ))) := by
      have h' : 1 - (1 - δ) * (1 - μ)⁻¹ * (1 - μ) = δ := by
        rw [mul_assoc, inv_mul_cancel₀ hμ'.ne']; ring
      rw [h', ← mul_div_assoc, le_div_iff₀ hδ0]
      linarith
    linarith
  have htend : Tendsto ψ (𝓝 (1 - μ)⁻¹) (𝓝 (ψ (1 - μ)⁻¹)) := by
    rw [hψ]
    refine tendsto_finsetSum _ fun x hx ↦ ?_
    by_cases hp : ν.real {x} = 0
    · simp only [hp, zero_mul]; exact tendsto_const_nhds
    · have hx1 : x ≠ 1 := by
        rintro rfl; exact hp (by simp [measureReal_def, h1])
      have hpos := one_sub_mul_pos_of_lt_one (lt_of_le_of_ne (hs x hx).2 hx1) hμ hΛpos.le le_rfl
      have hc : Continuous fun l : ℝ ↦ 1 - l * (x - μ) := by fun_prop
      exact (tendsto_const_nhds.div (hc.tendsto _) hpos.ne').const_mul _
  have hψΛ : ψ (1 - μ)⁻¹ ≤ 0 := by
    refine le_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Iio (1 - μ)⁻¹))) ?_
    filter_upwards [Ioo_mem_nhdsLT hΛpos] with l hl
    exact (hex l ⟨hl.1.le, hl.2⟩).le
  exact ⟨(1 - μ)⁻¹, ⟨hΛpos.le, le_rfl⟩, Or.inr (Or.inr ⟨h0, rfl, h1, hψΛ⟩)⟩

/-- **For a probability law $\nu$ concentrated on a finite subset of $[0, 1]$ and $\mu < 1$, the
least relative entropy $K(\nu, \mu)$ from $\nu$ to a probability law on $[0, 1]$ with mean at least
$\mu$ is finite, it is the supremum of $\int \log(1 - \lambda(x - \mu))\,d\nu(x)$ over
$0 \le \lambda < 1/(1 - \mu)$, and it is attained.** Let $s$ be a finite subset of $[0, 1]$, let
$\nu$ be a probability measure on $\mathbb{R}$ with $\nu(\mathbb{R} \setminus s) = 0$, let
$\mu < 1$, let $K(\nu, \mu) \in [0, \infty]$ be the infimum of the relative entropy
$\mathrm{KL}(\nu \,\|\, \nu')$ over the probability laws $\nu'$ on $[0, 1]$ with
$\int x \, d\nu'(x) \ge \mu$, and let $\varphi(\lambda) = \int \log(1 - \lambda(x - \mu))\,d\nu(x)$.
Then

1. $K(\nu, \mu) < \infty$;
2. $K(\nu, \mu)$ is the least upper bound of the numbers $\varphi(\lambda)$ with
   $0 \le \lambda < 1/(1 - \mu)$;
3. there is $\lambda^* \in [0, 1/(1 - \mu)]$ such that $K(\nu, \mu) = \varphi(\lambda^*)$, in one of
   three cases: $\lambda^* = 0$ and $\int x \, d\nu(x) \ge \mu$; or $\int x \, d\nu(x) < \mu$,
   $0 < \lambda^* < 1/(1 - \mu)$ and $\int \frac{x - \mu}{1 - \lambda^*(x - \mu)} \, d\nu(x) = 0$;
   or $\int x \, d\nu(x) < \mu$, $\lambda^* = 1/(1 - \mu)$, $\nu(\{1\}) = 0$ and
   $\int \frac{x - \mu}{1 - \lambda^*(x - \mu)} \, d\nu(x) \le 0$, with $1/0 = 0$;
4. the measure $\nu^* = h^+\,\nu + \big(1 - \int h \, d\nu\big)^+ \delta_1$, with
   $h(x) = 1/(1 - \lambda^*(x - \mu))$, the point mass $\delta_1$ at $1$ and $a^+ = \max(a, 0)$, is
   a probability law on $[0, 1]$ with $\int x \, d\nu^*(x) \ge \mu$ and
   $\mathrm{KL}(\nu \,\|\, \nu^*) = K(\nu, \mu)$.

When the mean of $\nu$ is at least $\mu$, for instance when $\mu \le 0$, the first case of item 3
holds and $K(\nu, \mu) = \varphi(0) = 0$. In the third case the supremum of item 2 is
$\varphi(1/(1 - \mu))$, the value at the end point, which lies outside the range of $\lambda$.

Source: in substance J. Honda and A. Takemura, *An asymptotically optimal bandit algorithm for
bounded support models*, Conference on Learning Theory (COLT), 2010, for the laws on $[0, 1]$. The
formula is used for index policies in O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz,
*Kullback–Leibler upper confidence bounds for optimal sequential allocation*, The Annals of
Statistics 41 (2013). -/
theorem kInf_eq_iSup {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Finset ℝ}
    (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) 1) (hνs : ν (↑s)ᶜ = 0) {μ : ℝ} (hμ : μ < 1) :
    kInf ν μ ≠ ⊤ ∧
    IsLUB ((fun l ↦ ∫ x, Real.log (1 - l * (x - μ)) ∂ν) '' Ico 0 (1 - μ)⁻¹)
      (kInf ν μ).toReal ∧
    ∃ l ∈ Icc 0 (1 - μ)⁻¹,
      ((l = 0 ∧ μ ≤ ∫ x, x ∂ν) ∨
        (∫ x, x ∂ν < μ ∧ 0 < l ∧ l < (1 - μ)⁻¹ ∧
          ∫ x, (x - μ) / (1 - l * (x - μ)) ∂ν = 0) ∨
        (∫ x, x ∂ν < μ ∧ l = (1 - μ)⁻¹ ∧ ν {1} = 0 ∧
          ∫ x, (x - μ) / (1 - l * (x - μ)) ∂ν ≤ 0)) ∧
      (kInf ν μ).toReal = ∫ x, Real.log (1 - l * (x - μ)) ∂ν ∧
      minimizingLaw ν μ l ∈ lawsAbove μ ∧ klDiv ν (minimizingLaw ν μ l) = kInf ν μ := by
  classical
  have hμ' : 0 < 1 - μ := sub_pos.2 hμ
  have hΛpos : 0 < (1 - μ)⁻¹ := inv_pos.2 hμ'
  have hν01 : ν (Icc 0 1)ᶜ = 0 :=
    measure_mono_null (show (Icc (0 : ℝ) 1)ᶜ ⊆ (↑s)ᶜ from fun x hx hxs ↦ hx (hs x hxs)) hνs
  have hI := integral_eq_sum hνs
  obtain ⟨l, hl, hcase⟩ := exists_maximizer hs hνs hμ
  have hp1 := sum_measureReal_eq_one hνs
  obtain ⟨hmem, hne, hval⟩ : minimizingLaw ν μ l ∈ lawsAbove μ ∧
      klDiv ν (minimizingLaw ν μ l) ≠ ⊤ ∧
      (klDiv ν (minimizingLaw ν μ l)).toReal = ∫ x, Real.log (1 - l * (x - μ)) ∂ν := by
    rcases hcase with ⟨rfl, hm⟩ | ⟨-, hl0, hlΛ, hψ⟩ | ⟨-, rfl, h1, hψ⟩
    · refine minimizingLaw_spec hs hνs hμ le_rfl hΛpos.le (fun x _ _ ↦ by simp) (by simp) ?_
        (Or.inl (by simp))
      have : ∑ x ∈ s, ν.real {x} * ((x - μ) / (1 - 0 * (x - μ))) =
          ∑ x ∈ s, ν.real {x} * x - μ := by
        simp only [zero_mul, sub_zero, div_one, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hp1, one_mul]
      rw [this, zero_mul, sub_zero, mul_one]
      linarith
    · exact minimizingLaw_spec hs hνs hμ hl0.le hlΛ.le
        (fun x hx _ ↦ one_sub_mul_pos (hs x hx) hl0.le hlΛ) (by rw [hψ, mul_zero])
        (by rw [hψ, zero_mul]) (Or.inl (by rw [hψ, mul_zero]))
    · have hΛ1 : 1 - (1 - μ)⁻¹ * (1 - μ) = 0 := by rw [inv_mul_cancel₀ hμ'.ne', sub_self]
      refine minimizingLaw_spec hs hνs hμ hΛpos.le le_rfl (fun x hx hx0 ↦ ?_)
        (mul_nonpos_of_nonneg_of_nonpos hΛpos.le hψ) (by rw [hΛ1, mul_zero]) (Or.inr hΛ1.le)
      have hx1 : x ≠ 1 := by rintro rfl; exact hx0 h1
      exact one_sub_mul_pos_of_lt_one (lt_of_le_of_ne (hs x hx).2 hx1) hμ hΛpos.le le_rfl
  have hend : l = (1 - μ)⁻¹ → ν {1} = 0 := fun heq ↦ by
    rcases hcase with ⟨rfl, -⟩ | ⟨-, -, hlt, -⟩ | ⟨-, -, h1, -⟩
    · exact absurd heq hΛpos.ne
    · exact absurd heq hlt.ne
    · exact h1
  have hlow : ∀ l' ∈ Ico (0 : ℝ) (1 - μ)⁻¹,
      ENNReal.ofReal (∫ x, Real.log (1 - l' * (x - μ)) ∂ν) ≤ kInf ν μ :=
    fun l' hl' ↦ ofReal_integral_log_le_kInf hν01 hl'.1 hl'.2
  have hφcont : ν {1} = 0 → Tendsto (fun l' ↦ ∫ x, Real.log (1 - l' * (x - μ)) ∂ν)
      (𝓝[<] (1 - μ)⁻¹) (𝓝 (∫ x, Real.log (1 - (1 - μ)⁻¹ * (x - μ)) ∂ν)) := by
    intro h1
    simp only [hI]
    refine (tendsto_finsetSum _ fun x hx ↦ ?_).mono_left nhdsWithin_le_nhds
    by_cases hp : ν.real {x} = 0
    · simp only [hp, zero_mul]; exact tendsto_const_nhds
    · have hx1 : x ≠ 1 := by
        rintro rfl; exact hp (by simp [measureReal_def, h1])
      have hpos := one_sub_mul_pos_of_lt_one (lt_of_le_of_ne (hs x hx).2 hx1) hμ hΛpos.le le_rfl
      have hc : Continuous fun l : ℝ ↦ 1 - l * (x - μ) := by fun_prop
      exact ((hc.tendsto _).log hpos.ne').const_mul _
  have hφl : ENNReal.ofReal (∫ x, Real.log (1 - l * (x - μ)) ∂ν) ≤ kInf ν μ := by
    rcases lt_or_eq_of_le hl.2 with hlt | heq
    · exact hlow l ⟨hl.1, hlt⟩
    · rw [heq]
      refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
        (hφcont (hend heq))) ?_
      filter_upwards [Ioo_mem_nhdsLT hΛpos] with l' hl'
      exact hlow l' ⟨hl'.1.le, hl'.2⟩
  have hKL : klDiv ν (minimizingLaw ν μ l) =
      ENNReal.ofReal (∫ x, Real.log (1 - l * (x - μ)) ∂ν) := by
    rw [← hval, ENNReal.ofReal_toReal hne]
  have hK : kInf ν μ = klDiv ν (minimizingLaw ν μ l) :=
    le_antisymm (iInf₂_le _ hmem) (hKL ▸ hφl)
  have hKne : kInf ν μ ≠ ⊤ := hK ▸ hne
  have hKval : (kInf ν μ).toReal = ∫ x, Real.log (1 - l * (x - μ)) ∂ν := by rw [hK, hval]
  refine ⟨hKne, ⟨?_, ?_⟩, l, hl, ?_, hKval, hmem, hK.symm⟩
  · rintro _ ⟨l', hl', rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hKne).1 (hlow l' hl')
  · intro b hb
    rw [hKval]
    rcases lt_or_eq_of_le hl.2 with hlt | heq
    · exact hb ⟨l, ⟨hl.1, hlt⟩, rfl⟩
    · rw [heq]
      refine le_of_tendsto (hφcont (hend heq)) ?_
      filter_upwards [Ioo_mem_nhdsLT hΛpos] with l' hl'
      exact hb ⟨l', ⟨hl'.1.le, hl'.2⟩, rfl⟩
  · simpa only [hI] using hcase

/-! ### Comparison with the mean only -/

-- The binary relative entropy of the means is a lower bound.
private theorem binaryRelativeEntropy_le_kInf_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) {m μ : I} (hm : ∫ x, x ∂ν = m) (hmμ : m ≤ μ) (hμ : (μ : ℝ) < 1) :
    binaryRelativeEntropy m μ ≤ kInf ν μ := by
  have hμ0 : (0 : ℝ) ≤ μ := μ.2.1
  have hm0 : (0 : ℝ) ≤ m := m.2.1
  have hmμ' : (m : ℝ) ≤ μ := hmμ
  have hμ' : 0 < 1 - (μ : ℝ) := sub_pos.2 hμ
  have hΛpos : 0 < (1 - (μ : ℝ))⁻¹ := inv_pos.2 hμ'
  have hB : ∀ l ∈ Ico (0 : ℝ) (1 - μ)⁻¹, ENNReal.ofReal ((1 - m) * Real.log (1 + l * μ) +
      m * Real.log (1 - l * (1 - μ))) ≤ kInf ν μ := by
    intro l hl
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_integral_log_le_kInf hν hl.1 hl.2)
    have hA : 0 < 1 + l * μ := by
      have := one_sub_mul_pos (x := 0) (μ := μ) ⟨le_rfl, zero_le_one⟩ hl.1 hl.2
      linarith
    have hBp : 0 < 1 - l * (1 - μ) := one_sub_mul_pos ⟨zero_le_one, le_rfl⟩ hl.1 hl.2
    have hpt : ∀ᵐ x ∂ν, Real.log (1 + l * μ) +
        (Real.log (1 - l * (1 - μ)) - Real.log (1 + l * μ)) * x ≤
          Real.log (1 - l * (x - μ)) := by
      filter_upwards [ae_mem_Icc hν] with x hx
      have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hA) (mem_Ioi.2 hBp)
        (sub_nonneg.2 hx.2) hx.1 (by ring : (1 - x) + x = 1)
      simp only [smul_eq_mul] at h
      have heq : (1 - x) * (1 + l * μ) + x * (1 - l * (1 - μ)) = 1 - l * (x - μ) := by ring
      rw [heq] at h
      linarith
    have hi : Integrable (fun x : ℝ ↦ Real.log (1 + l * μ) +
        (Real.log (1 - l * (1 - μ)) - Real.log (1 + l * μ)) * x) ν :=
      (integrable_const _).add ((integrable_id_of_unit hν).const_mul _)
    have hint := integral_mono_ae hi (integrable_log_of_unit hν hl.1 hl.2) hpt
    rw [integral_add (integrable_const _) ((integrable_id_of_unit hν).const_mul _),
      integral_const, integral_const_mul, hm] at hint
    simp only [probReal_univ, smul_eq_mul, one_mul] at hint
    linarith
  rcases eq_or_lt_of_le hm0 with hm | hm
  · have hm' : (m : ℝ) = 0 := hm.symm
    have hkl : binaryRelativeEntropy m μ = ENNReal.ofReal (Real.log (1 / (1 - μ))) := by
      rw [binaryRelativeEntropy_eq_ofReal m μ (fun _ ↦ Subtype.ext hm')
        (fun h ↦ by simp [h] at hμ)]
      simp [hm']
    rw [hkl]
    have h1 : 1 + (1 - (μ : ℝ))⁻¹ * μ = 1 / (1 - μ) := by field_simp; ring
    have hpos : (0 : ℝ) < 1 + (1 - (μ : ℝ))⁻¹ * μ := by
      have := mul_nonneg hΛpos.le hμ0; linarith
    have hlim : Tendsto (fun l ↦ ENNReal.ofReal ((1 - m) * Real.log (1 + l * μ) +
        m * Real.log (1 - l * (1 - μ)))) (𝓝[<] (1 - (μ : ℝ))⁻¹)
        (𝓝 (ENNReal.ofReal (Real.log (1 / (1 - μ))))) := by
      simp only [hm', sub_zero, one_mul, zero_mul, add_zero]
      rw [← h1]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hc : Continuous fun l : ℝ ↦ 1 + l * μ := by fun_prop
      exact ((hc.tendsto _).log hpos.ne').mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hΛpos] with l hl
    exact hB l ⟨hl.1.le, hl.2⟩
  · have hμpos : (0 : ℝ) < μ := lt_of_lt_of_le hm hmμ'
    have hden : 0 < (μ : ℝ) * (1 - μ) := mul_pos hμpos hμ'
    have hl₀0 : 0 ≤ ((μ : ℝ) - m) / ((μ : ℝ) * (1 - (μ : ℝ))) := div_nonneg (by linarith) hden.le
    have hl₀1 : ((μ : ℝ) - m) / ((μ : ℝ) * (1 - (μ : ℝ))) < (1 - (μ : ℝ))⁻¹ := by
      rw [div_lt_iff₀ hden,
        show (1 - (μ : ℝ))⁻¹ * ((μ : ℝ) * (1 - (μ : ℝ))) = μ by field_simp]
      linarith
    have hA' : 1 + ((μ : ℝ) - m) / ((μ : ℝ) * (1 - (μ : ℝ))) * μ =
        (1 - (m : ℝ)) / (1 - (μ : ℝ)) := by
      field_simp; ring
    have hB' : 1 - ((μ : ℝ) - m) / ((μ : ℝ) * (1 - (μ : ℝ))) * (1 - (μ : ℝ)) =
        (m : ℝ) / μ := by
      field_simp; ring
    have h := hB _ ⟨hl₀0, hl₀1⟩
    rw [hA', hB'] at h
    rw [binaryRelativeEntropy_eq_ofReal m μ (fun h ↦ by simp [h] at hμpos)
      (fun h ↦ by simp [h] at hμ)]
    convert h using 2
    ring

/-- **For a probability law $\nu$ on $[0, 1]$ with mean $m \le \mu < 1$, the least relative entropy
$K(\nu, \mu)$ from $\nu$ to a probability law on $[0, 1]$ with mean at least $\mu$ is at least the
binary relative entropy $\mathrm{kl}(m, \mu)$ and at least $2(\mu - m)^2$, with equality
$K = \mathrm{kl}(m, \mu)$ for the law on $\{0, 1\}$ with mean $m$.** Let $\nu$ be a probability
measure on $\mathbb{R}$ with $\nu(\mathbb{R} \setminus [0, 1]) = 0$ and mean
$m = \int x \, d\nu(x)$, let $\mu \in [0, 1)$ with $m \le \mu$, let $\mathrm{Ber}(p)$ be the law
that puts mass $p$ on $1$ and $1 - p$ on $0$, let
$\mathrm{kl}(m, \mu) = \mathrm{KL}(\mathrm{Ber}(m) \,\|\, \mathrm{Ber}(\mu))$, and let
$K(\rho, \mu) \in [0, \infty]$ be the infimum of the relative entropy
$\mathrm{KL}(\rho \,\|\, \nu')$ over the probability laws $\nu'$ on $[0, 1]$ with
$\int x \, d\nu'(x) \ge \mu$. Then

1. $\mathrm{kl}(m, \mu) \le K(\nu, \mu)$;
2. $2(\mu - m)^2 \le K(\nu, \mu)$;
3. $K(\mathrm{Ber}(m), \mu) = \mathrm{kl}(m, \mu)$.

Source: item 2 follows from item 1 and the binary Pinsker inequality, Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press, 2025, Theorem 7.10. Item
1 also follows from the inequality $\mathrm{KL}(\nu \,\|\, \nu') \ge \mathrm{kl}\big(\int x \,
d\nu(x), \int x \, d\nu'(x)\big)$ for laws on $[0, 1]$, as $\mathrm{kl}(m, \cdot)$ increases on $[m,
1]$ (not formalized): A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true
shape of regret in bandit problems*, Mathematics of Operations Research 44(2), 2019. Derived here:
items 1 and 3, with their proofs. -/
theorem binaryRelativeEntropy_le_kInf {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) {m μ : I} (hm : ∫ x, x ∂ν = m) (hmμ : m ≤ μ)
    (hμ : (μ : ℝ) < 1) :
    binaryRelativeEntropy m μ ≤ kInf ν μ ∧
    ENNReal.ofReal (2 * ((μ : ℝ) - m) ^ 2) ≤ kInf ν μ ∧
    kInf (bernoulliMeasure (1 : ℝ) 0 m) μ = binaryRelativeEntropy m μ := by
  have h1 := binaryRelativeEntropy_le_kInf_aux hν hm hmμ hμ
  have hcompl : ∀ p : I, bernoulliMeasure (1 : ℝ) 0 p (Icc 0 1)ᶜ = 0 := fun p ↦ by
    rw [bernoulliMeasure_def]
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
  have hmeanB : ∀ p : I, ∫ x, x ∂bernoulliMeasure (1 : ℝ) 0 p = p := fun p ↦ by
    rw [integral_bernoulliMeasure]; simp
  refine ⟨h1, ?_, ?_⟩
  · rcases eq_or_lt_of_le (μ.2.1 : (0 : ℝ) ≤ μ) with h0 | h0
    · have : (m : ℝ) = 0 := le_antisymm (h0 ▸ hmμ) m.2.1
      rw [← h0, this]; simp
    · refine le_trans ?_ h1
      rw [binaryRelativeEntropy_eq_ofReal m μ (fun h ↦ by simp [h] at h0)
        (fun h ↦ by simp [h] at hμ)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc m.2.1 m.2.2 h0 hμ
      nlinarith [this]
  · refine le_antisymm ?_ (binaryRelativeEntropy_le_kInf_aux (hcompl m) (hmeanB m) hmμ hμ)
    refine (iInf₂_le (bernoulliMeasure (1 : ℝ) 0 μ) ⟨inferInstance, hcompl μ, ?_⟩).trans
      (klDiv_bernoulliMeasure one_ne_zero m μ).le
    rw [hmeanB]

/-- **For a probability law $\nu$ on $[0, 1]$ and $\mu < 1$, the least relative entropy from $\nu$
to a probability law on $[0, 1]$ with mean at least $\mu$ is $0$ exactly when the mean of $\nu$ is
at least $\mu$.** Let $\nu$ be a probability measure on $\mathbb{R}$ with
$\nu(\mathbb{R} \setminus [0, 1]) = 0$, let $\mu < 1$, and let $K(\nu, \mu) \in [0, \infty]$ be the
infimum of the relative entropy $\mathrm{KL}(\nu \,\|\, \nu')$ over the probability laws $\nu'$ on
$[0, 1]$ with $\int x \, d\nu'(x) \ge \mu$. Then $K(\nu, \mu) = 0$ if and only if
$\int x \, d\nu(x) \ge \mu$.

Source: derived here. -/
theorem kInf_eq_zero_iff {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0)
    {μ : ℝ} (hμ : μ < 1) : kInf ν μ = 0 ↔ μ ≤ ∫ x, x ∂ν := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hm0 : 0 ≤ ∫ x, x ∂ν := integral_nonneg_of_ae ((ae_mem_Icc hν).mono fun x hx ↦ hx.1)
    have hm1 : ∫ x, x ∂ν ≤ 1 := by
      have := integral_mono_ae (integrable_id_of_unit hν) (integrable_const (1 : ℝ))
        ((ae_mem_Icc hν).mono fun x hx ↦ hx.2)
      simpa using this
    have hμ0 : 0 ≤ μ := hm0.trans hlt.le
    have h2 := (binaryRelativeEntropy_le_kInf hν (m := ⟨_, hm0, hm1⟩) (μ := ⟨μ, hμ0, hμ.le⟩)
      rfl hlt.le hμ).2.1
    have h' : kInf ν ((⟨μ, hμ0, hμ.le⟩ : I) : ℝ) = 0 := h
    rw [h', nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    simp only at h2
    nlinarith
  · intro h
    exact le_antisymm ((iInf₂_le ν ⟨inferInstance, hν, h⟩).trans (klDiv_self ν).le) zero_le

/-- **For every measure $\nu$ on $\mathbb{R}$, the least relative entropy from $\nu$ to a
probability law on $[0, 1]$ with mean at least $\mu$ does not decrease in $\mu$.** Let $\nu$ be a
measure on $\mathbb{R}$ and let $K(\nu, \mu) \in [0, \infty]$ be the infimum of the relative entropy
$\mathrm{KL}(\nu \,\|\, \nu')$ over the probability laws $\nu'$ on $[0, 1]$ with
$\int x \, d\nu'(x) \ge \mu$. Then $K(\nu, \mu_1) \le K(\nu, \mu_2)$ for all real numbers
$\mu_1 \le \mu_2$.

Source: derived here. -/
theorem monotone_kInf (ν : Measure ℝ) : Monotone (kInf ν) := fun _ _ h ↦
  biInf_mono fun _ hν' ↦ ⟨hν'.1, hν'.2.1, h.trans hν'.2.2⟩

/-! ### A deviation bound -/

/-- **For independent random variables $X_1, \dots, X_n$ in $[0, 1]$ whose means are at least $\mu$,
every $0 \le \lambda < 1/(1 - \mu)$ and every real $u$, the probability that
$\frac1n \sum_i \log(1 - \lambda(X_i - \mu)) \ge u$ is at most $e^{-nu}$.** Let $P$ be a probability
measure, let $n \ge 0$, let $X_1, \dots, X_n$ be independent real random variables with
$X_i \in [0, 1]$ almost surely and $\mathbb{E}[X_i] \ge \mu$ for every $i$, let
$0 \le \lambda < 1/(1 - \mu)$ and let $u$ be real. Then
$$P\Big( \frac1n \sum_{i=1}^n \log(1 - \lambda(X_i - \mu)) \ge u \Big) \le e^{-nu}.$$
The laws of the $X_i$ may differ. For $n = 0$ the average is read as $0$, and the bound is $1$.

Source: for variables with the same law and mean $\mu$, this is, in substance, the step for one
$\lambda$ in the proof of the deviation bound for the empirical least divergence of O. Cappé, A.
Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper confidence bounds for
optimal sequential allocation*, The Annals of Statistics 41 (2013). Derived here: variables with
different laws and with means at least $\mu$. -/
theorem measureReal_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hX : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc 0 1) {μ l : ℝ}
    (hmean : ∀ i, μ ≤ ∫ ω, X i ω ∂P) (hl0 : 0 ≤ l) (hl1 : l < (1 - μ)⁻¹) (u : ℝ) :
    P.real {ω | u ≤ (∑ i, Real.log (1 - l * (X i ω - μ))) / n} ≤ Real.exp (-(n * u)) := by
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Ω → ℝ, Y = fun i ω ↦ 1 - l * (X i ω - μ) := ⟨_, rfl⟩
  have hYX : ∀ i ω, 1 - l * (X i ω - μ) = Y i ω := fun i ω ↦ by rw [hY]
  simp only [hYX]
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ by
    rw [hY]; exact measurable_const.sub (measurable_const.mul ((hXm i).sub measurable_const))
  have hYpos : ∀ i, ∀ᵐ ω ∂P, 0 < Y i ω := fun i ↦
    (hX i).mono fun ω hω ↦ by rw [← hYX]; exact one_sub_mul_pos hω hl0 hl1
  have hYle : ∀ i, ∀ᵐ ω ∂P, Y i ω ≤ 1 + l * μ := fun i ↦
    (hX i).mono fun ω hω ↦ by rw [← hYX]; nlinarith [hω.1]
  have hind' : iIndepFun Y P := by
    rw [hY]
    exact hind.comp (fun _ x ↦ 1 - l * (x - μ)) fun _ ↦ by fun_prop
  have hXint : ∀ i, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hXm i).aestronglyMeasurable 1 ((hX i).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])
  have hEY : ∀ i, ∫ ω, Y i ω ∂P = 1 - l * (∫ ω, X i ω ∂P - μ) := fun i ↦ by
    have : Y i = fun ω ↦ (1 + l * μ) - l * X i ω := by
      rw [hY]; ext ω; ring
    rw [this, integral_sub (integrable_const _) ((hXint i).const_mul l), integral_const,
      integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hEY1 : ∀ i, ∫ ω, Y i ω ∂P ≤ 1 := fun i ↦ by
    rw [hEY]; nlinarith [hmean i]
  have hEY0 : ∀ i, 0 ≤ ∫ ω, Y i ω ∂P := fun i ↦
    integral_nonneg_of_ae ((hYpos i).mono fun ω h ↦ h.le)
  have hprod : ∫ ω, ∏ i, Y i ω ∂P = ∏ i, ∫ ω, Y i ω ∂P :=
    hind'.integral_fun_prod_eq_prod_integral fun i ↦ (hYm i).aestronglyMeasurable
  have hprod1 : ∫ ω, ∏ i, Y i ω ∂P ≤ 1 := by
    rw [hprod]; exact Finset.prod_le_one₀ (fun i _ ↦ hEY0 i) fun i _ ↦ hEY1 i
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, div_zero, zero_mul,
      neg_zero, Real.exp_zero]
    exact measureReal_le_one
  have hall : ∀ᵐ ω ∂P, ∀ i, 0 < Y i ω := ae_all_iff.2 hYpos
  have hZnn : 0 ≤ᵐ[P] fun ω ↦ ∏ i, Y i ω :=
    hall.mono fun ω h ↦ Finset.prod_nonneg fun i _ ↦ (h i).le
  have hZint : Integrable (fun ω ↦ ∏ i, Y i ω) P := by
    refine Integrable.of_bound
      (Finset.measurable_fun_prod _ fun i _ ↦ hYm i).aestronglyMeasurable ((1 + l * μ) ^ n) ?_
    filter_upwards [hall, ae_all_iff.2 hYle] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (h1 i).le)]
    calc ∏ i, Y i ω ≤ ∏ _i : Fin n, (1 + l * μ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (h1 i).le) fun i _ ↦ h2 i
      _ = (1 + l * μ) ^ n := by simp
  have hM := mul_meas_ge_le_integral_of_nonneg hZnn hZint (Real.exp (n * u))
  have hsub : {ω | u ≤ (∑ i, Real.log (Y i ω)) / n} ≤ᵐ[P]
      {ω | Real.exp (n * u) ≤ ∏ i, Y i ω} := by
    filter_upwards [hall] with ω h hω
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [le_div_iff₀ hn'] at hω
    calc Real.exp (n * u) ≤ Real.exp (∑ i, Real.log (Y i ω)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = ∏ i, Y i ω := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (h i)
  have hB : P.real {ω | u ≤ (∑ i, Real.log (Y i ω)) / n} ≤
      P.real {ω | Real.exp (n * u) ≤ ∏ i, Y i ω} := by
    simp only [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
  calc P.real {ω | u ≤ (∑ i, Real.log (Y i ω)) / n} * Real.exp (n * u)
      ≤ P.real {ω | Real.exp (n * u) ≤ ∏ i, Y i ω} * Real.exp (n * u) :=
        mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    _ = Real.exp (n * u) * P.real {ω | Real.exp (n * u) ≤ ∏ i, Y i ω} := mul_comm _ _
    _ ≤ ∫ ω, ∏ i, Y i ω ∂P := hM
    _ ≤ 1 := hprod1

end MathlibExt.InformationTheory.LeastDivergenceAboveMean
