/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stopping a sum at a random time without bias

The value of a policy is an infinite sum, and a simulation has to stop. Stopping after a fixed
number of steps can leave a bias: the first three terms of $\sum_n (1/2)^n$ add to $7/4$, not $2$.
Can a simulation stop after finitely many steps and still be right on average?

On a probability space with law $P$, let $N$ be a measurable random time taking values in $\mathbb
N$ and let $G(n) = P(N \ge n)$. For real terms $\Delta_n$, write $Z = \sum_{n=0}^{N} \Delta_n /
G(n)$, with $x / 0 = 0$.

* `stopTail`: $G(n) = P(N \ge n)$.
* `randomTruncation`: $Z = \sum_{n=0}^{N} \Delta_n / G(n)$, with $x / 0 = 0$.
* `integral_randomTruncation`: for integrable random terms $\Delta_n$ with
  $\sum_n \mathbb E|\Delta_n| < \infty$ and a random time $N$ independent of each $\Delta_n$ with
  $G(n) > 0$ for every $n$, $Z$ is integrable, $\mathbb E|Z| \le \sum_n \mathbb E|\Delta_n|$ and
  $\mathbb E Z = \sum_n \mathbb E \Delta_n$.
* `integral_sum_range_eq_tsum_pow_mul`: for $0 \le \gamma < 1$, almost everywhere strongly
  measurable rewards $r_n$ bounded almost surely by a common constant and a random time $N$
  independent of each $r_n$ with $P(N \ge n) = \gamma^n$, the undiscounted sum $\sum_{n=0}^{N} r_n$
  has mean $\sum_n \gamma^n \mathbb E r_n$, and $\mathbb E[N + 1] = 1/(1 - \gamma)$.
* `integral_sq_randomTruncation`: for deterministic terms $\Delta_n$ and $G(n) > 0$ for every $n$,
  $\mathbb E Z^2 = \sum_{m, n} \Delta_m \Delta_n / G(\min(m, n))$ when
  $\sum_{m, n} |\Delta_m \Delta_n| / G(\min(m, n)) < \infty$.
* `integral_sq_randomTruncation_geometric`: for deterministic terms $\Delta_n = \gamma^n r_n$ with
  $\gamma \ge 0$ and $|r_n| \le 1$, and $G(n) = \rho^n$ with $\rho < 1$: if $\gamma^2 < \rho$, then
  $\mathbb E Z^2 \le \frac{1 + \gamma}{1 - \gamma} \cdot \frac{1}{1 - \gamma^2/\rho}$, with equality
  when every $r_n = 1$; if $0 < \rho \le \gamma^2$ and every $r_n = 1$, then
  $\mathbb E Z^2 = \infty$.

**Reading.** For integrable random terms $\Delta_n$ with $\sum_n \mathbb E|\Delta_n| < \infty$, take
$N$ independent of each term with $G(n) > 0$ for every $n$. Dividing each term up to $N$ by its
probability of being included gives an estimate with mean $\sum_n \mathbb E\Delta_n$. For $0 \le
\gamma < 1$, the law $G(n) = \gamma^n$ models a run that stops after each step with probability $1 -
\gamma$. If $N$ is independent of each almost everywhere strongly measurable reward $r_n$ and the
rewards have a common almost sure bound in absolute value, the undiscounted sum through $N$ has mean
$\sum_n \gamma^n \mathbb E r_n$ and contains $1/(1 - \gamma)$ rewards on average. For deterministic
terms $\Delta_n = \gamma^n r_n$ with $\gamma \ge 0$, $|r_n| \le 1$ and $G(n) = \rho^n$ with $0 <
\rho < 1$, the second moment is finite and at most $\frac{1 + \gamma}{1 - \gamma} \cdot \frac{1}{1 -
\gamma^2/\rho}$ when $\gamma^2 < \rho$, and the extended second moment is infinite when $\rho \le
\gamma^2$ and every $r_n = 1$.



## References

* C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE models*,
  Operations Research 63 (2015).
* D. McLeish, *A general method for debiasing a Monte Carlo estimator*, Monte Carlo Methods and
  Applications 17 (2011).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, 1st ed.,
  Wiley, 1994, Section 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MathlibExt.Probability.RandomTruncation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Real tail mass of a natural-number-valued function.** For a measure $P$ on $\Omega$, a
function $N : \Omega \to \mathbb N$ and $n \in \mathbb N$, let $G(n)$ be the outer measure of
$\{\omega : N(\omega) \ge n\}$ under $P$, expressed as a real number, with infinite mass mapped to
$0$. For a probability measure and measurable $N$, this is $P(N \ge n)$.

Source: for a probability measure and measurable $N$, the tail probabilities used as denominators
are those in D. McLeish, *A general method for debiasing a Monte Carlo estimator*, Monte Carlo
Methods and Applications 17 (2011), and C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square
root convergence for SDE models*, Operations Research 63 (2015). -/
noncomputable def stopTail (P : Measure Ω) (N : Ω → ℕ) (n : ℕ) : ℝ :=
  P.real {ω | n ≤ N ω}

/-- **A stopped sum weighted by reciprocal tail masses.** For a measure $P$ on $\Omega$, real
functions $\Delta_0, \Delta_1, \dots$ on $\Omega$ and a function $N : \Omega \to \mathbb N$, let
$G(n)$ be the outer measure of $\{\omega : N(\omega) \ge n\}$ under $P$, expressed as a real number,
with infinite mass mapped to $0$. The stopped sum is $$Z(\omega) = \sum_{n=0}^{N(\omega)}
\frac{\Delta_n(\omega)}{G(n)},$$ with the convention $x / 0 = 0$.

Source: for a probability measure and positive tail probabilities, this is the randomly truncated
estimator of C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE
models*, Operations Research 63 (2015), and D. McLeish, *A general method for debiasing a Monte
Carlo estimator*, Monte Carlo Methods and Applications 17 (2011), in substance. The definition above
totalizes the same formula for arbitrary measures. -/
noncomputable def randomTruncation (P : Measure Ω) (Δ : ℕ → Ω → ℝ) (N : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (N ω + 1), Δ n ω / stopTail P N n

/-! ### Helpers -/

-- The event that the random time is at least `n` is measurable.
private theorem measurableSet_le_N {N : Ω → ℕ} (hN : Measurable N) (n : ℕ) :
    MeasurableSet {ω | n ≤ N ω} :=
  hN (MeasurableSet.of_discrete (s := {k : ℕ | n ≤ k}))

-- With `N` independent of `X`, `E[1{N ≥ n} X] = P(N ≥ n) E[X]`.
@[nolint unusedArguments]
private theorem integral_indicator_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {N : Ω → ℕ} (hN : Measurable N) (hX : AEStronglyMeasurable X P) (hind : IndepFun X N P)
    (n : ℕ) :
    ∫ ω, Set.indicator {ω | n ≤ N ω} X ω ∂P = stopTail P N n * ∫ ω, X ω ∂P := by
  set φ : ℕ → ℝ := Set.indicator {k : ℕ | n ≤ k} (fun _ ↦ 1) with hφ
  have h1 : (fun ω ↦ Set.indicator {ω | n ≤ N ω} X ω) = fun ω ↦ (φ ∘ N) ω * (id ∘ X) ω := by
    ext ω
    by_cases h : n ≤ N ω <;> simp [hφ, h]
  have hind' : IndepFun (φ ∘ N) (id ∘ X) P :=
    hind.symm.comp (measurable_of_countable φ) measurable_id
  have hφm : AEStronglyMeasurable (φ ∘ N) P :=
    ((measurable_of_countable φ).comp hN).aestronglyMeasurable
  rw [h1, hind'.integral_fun_mul_eq_mul_integral hφm hX]
  congr 1
  have h2 : (φ ∘ N) = Set.indicator {ω | n ≤ N ω} 1 := by
    ext ω
    by_cases h : n ≤ N ω <;> simp [hφ, h]
  rw [h2, integral_indicator_one (measurableSet_le_N hN n)]
  rfl

-- The random truncation is a measurable function, up to a null set.
private theorem aestronglyMeasurable_randomTruncation {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {N : Ω → ℕ} (hN : Measurable N) (hΔ : ∀ n, AEStronglyMeasurable (Δ n) P) :
    AEStronglyMeasurable (randomTruncation P Δ N) P := by
  set Δ' : ℕ → Ω → ℝ := fun n ↦ (hΔ n).mk (Δ n) with hΔ'
  have hm : ∀ n, Measurable (Δ' n) := fun n ↦ (hΔ n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, ∀ n, Δ n ω = Δ' n ω := ae_all_iff.2 fun n ↦ (hΔ n).ae_eq_mk
  set g : Ω × ℕ → ℝ := fun p ↦ ∑ n ∈ Finset.range (p.2 + 1), Δ' n p.1 / stopTail P N n with hg
  have hgm : Measurable g := measurable_from_prod_countable_left fun k ↦ by
    simp only [hg]
    exact Finset.measurable_sum _ fun n _ ↦ (hm n).div_const _
  refine (hgm.comp (measurable_id.prodMk hN)).aestronglyMeasurable.congr ?_
  filter_upwards [hae] with ω hω
  simp only [Function.comp, hg, randomTruncation, hω, id]

-- A function that is at every point a finite sum of terms of a series of integrable functions,
-- whose integrals of absolute values are summable, is integrable, the integral of its absolute
-- value is at most that sum, and its integral is the sum of the integrals.
private theorem integrable_of_finite_sums {ι : Type*} [Countable ι] {P : Measure Ω} {f : Ω → ℝ}
    {F : ι → Ω → ℝ} (hf : AEStronglyMeasurable f P) (hF : ∀ i, Integrable (F i) P)
    (hs : Summable fun i ↦ ∫ ω, |F i ω| ∂P) (s : Ω → Finset ι)
    (hfs : ∀ ω, f ω = ∑ i ∈ s ω, F i ω) (hzero : ∀ ω i, i ∉ s ω → F i ω = 0) :
    Integrable f P ∧ ∫ ω, |f ω| ∂P ≤ ∑' i, ∫ ω, |F i ω| ∂P ∧
      ∫ ω, f ω ∂P = ∑' i, ∫ ω, F i ω ∂P := by
  have hlin : ∀ i, ∫⁻ ω, ‖F i ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |F i ω| ∂P) := by
    intro i
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF i)]
    simp only [Real.norm_eq_abs]
  have hfin : ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂P = ENNReal.ofReal (∑' i, ∫ ω, |F i ω| ∂P) := by
    simp only [hlin]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun ω ↦ abs_nonneg _) hs]
  have hle : ∫⁻ ω, ‖f ω‖ₑ ∂P ≤ ENNReal.ofReal (∑' i, ∫ ω, |F i ω| ∂P) := by
    rw [← hfin, ← lintegral_tsum fun i ↦ (hF i).1.eNorm]
    refine lintegral_mono fun ω ↦ ?_
    rw [hfs]
    exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
  have hInt : Integrable f P :=
    ⟨hf, hasFiniteIntegral_iff_eNorm.2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_, ?_⟩
  · have h := integral_norm_eq_lintegral_eNorm hf
    simp only [Real.norm_eq_abs] at h
    rw [h]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ integral_nonneg fun ω ↦ abs_nonneg _)]
  · have hft : ∀ ω, f ω = ∑' i, F i ω := fun ω ↦ by
      rw [hfs, tsum_eq_sum fun i hi ↦ hzero ω i hi]
    simp_rw [hft]
    rw [integral_tsum (fun i ↦ (hF i).1) (by rw [hfin]; exact ENNReal.ofReal_ne_top)]

/-! ### No bias -/

/-- **For integrable random terms $\Delta_n$ with $\sum_n \mathbb E|\Delta_n| < \infty$ and a random
time $N$ independent of each $\Delta_n$ with $P(N \ge n) > 0$ for every $n$, the sum stopped at $N$
with each term divided by $P(N \ge n)$ is integrable, the mean of its absolute value is at most
$\sum_n \mathbb E|\Delta_n|$, and its mean is $\sum_n \mathbb E \Delta_n$.** Let $P$ be a
probability measure on $\Omega$, let $\Delta_0, \Delta_1, \dots$ be integrable real random variables
with $\sum_n \mathbb E|\Delta_n| < \infty$, and let $N : \Omega \to \mathbb N$ be a measurable
function such that $N$ and $\Delta_n$ are independent for every $n$ and $G(n) = P(N \ge n) > 0$ for
every $n$. Let $Z = \sum_{n=0}^{N} \Delta_n / G(n)$. Then

1. $Z$ is integrable;
2. $\mathbb E|Z| \le \sum_n \mathbb E|\Delta_n|$;
3. $\mathbb E Z = \sum_n \mathbb E \Delta_n$.

Source: in substance C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence
for SDE models*, Operations Research 63 (2015), and D. McLeish, *A general method for debiasing a
Monte Carlo estimator*, Monte Carlo Methods and Applications 17 (2011). -/
theorem integral_randomTruncation {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {N : Ω → ℕ} (hN : Measurable N) (hint : ∀ n, Integrable (Δ n) P)
    (hind : ∀ n, IndepFun (Δ n) N P) (hsum : Summable fun n ↦ ∫ ω, |Δ n ω| ∂P)
    (hG : ∀ n, 0 < stopTail P N n) :
    Integrable (randomTruncation P Δ N) P ∧
    ∫ ω, |randomTruncation P Δ N ω| ∂P ≤ ∑' n, ∫ ω, |Δ n ω| ∂P ∧
    ∫ ω, randomTruncation P Δ N ω ∂P = ∑' n, ∫ ω, Δ n ω ∂P := by
  set F : ℕ → Ω → ℝ := fun n ↦ Set.indicator {ω | n ≤ N ω} (fun ω ↦ Δ n ω / stopTail P N n)
    with hF
  have hFint : ∀ n, Integrable (F n) P := fun n ↦
    ((hint n).div_const _).indicator (measurableSet_le_N hN n)
  have hFabs : ∀ n, ∫ ω, |F n ω| ∂P = ∫ ω, |Δ n ω| ∂P := by
    intro n
    have h1 : (fun ω ↦ |F n ω|) =
        Set.indicator {ω | n ≤ N ω} (fun ω ↦ |Δ n ω| / stopTail P N n) := by
      ext ω
      by_cases h : n ≤ N ω <;> simp [hF, h, abs_div, abs_of_pos (hG n)]
    have hind' : IndepFun (fun ω ↦ |Δ n ω| / stopTail P N n) N P :=
      (hind n).comp (φ := fun x ↦ |x| / stopTail P N n) (by fun_prop) measurable_id
    rw [h1, integral_indicator_eq hN ((hint n).abs.div_const _).aestronglyMeasurable hind' n,
      integral_div, mul_div_cancel₀ _ (hG n).ne']
  have hFeq : ∀ n, ∫ ω, F n ω ∂P = ∫ ω, Δ n ω ∂P := by
    intro n
    have hind' : IndepFun (fun ω ↦ Δ n ω / stopTail P N n) N P :=
      (hind n).comp (φ := fun x ↦ x / stopTail P N n) (by fun_prop) measurable_id
    rw [integral_indicator_eq hN ((hint n).div_const _).aestronglyMeasurable hind' n,
      integral_div, mul_div_cancel₀ _ (hG n).ne']
  have h := integrable_of_finite_sums
    (aestronglyMeasurable_randomTruncation (P := P) hN fun n ↦ (hint n).1) hFint
    (by simpa only [hFabs] using hsum) (fun ω ↦ Finset.range (N ω + 1))
    (fun ω ↦ Finset.sum_congr rfl fun n hn ↦ by
      have : n ≤ N ω := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      simp [hF, this])
    (fun ω n hn ↦ by
      have : ¬ n ≤ N ω := fun h ↦ hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp [hF, this])
  simp only [hFabs, hFeq] at h
  exact h

/-! ### The discount as a chance to stop -/

-- The first two items of the discount theorem.
private theorem discount_aux {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → Ω → ℝ}
    {N : Ω → ℕ} {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hN : Measurable N)
    (hr : ∀ n, AEStronglyMeasurable (r n) P) (hB : ∀ n, ∀ᵐ ω ∂P, |r n ω| ≤ B)
    (hind : ∀ n, IndepFun (r n) N P) (hG : ∀ n, stopTail P N n = γ ^ n) :
    Integrable (fun ω ↦ ∑ n ∈ Finset.range (N ω + 1), r n ω) P ∧
    ∫ ω, ∑ n ∈ Finset.range (N ω + 1), r n ω ∂P = ∑' n, γ ^ n * ∫ ω, r n ω ∂P := by
  have hrint : ∀ n, Integrable (r n) P := fun n ↦
    Integrable.of_bound (hr n) B ((hB n).mono fun ω h ↦ by rwa [Real.norm_eq_abs])
  rcases eq_or_lt_of_le hγ0 with h0 | hpos
  · subst h0
    have hN0 : ∀ᵐ ω ∂P, N ω = 0 := by
      have h1 := hG 1
      simp only [stopTail, pow_one] at h1
      have h2 : P {ω | 1 ≤ N ω} = 0 := (measureReal_eq_zero_iff).1 h1
      refine ae_iff.2 ?_
      have h3 : {ω | ¬ N ω = 0} = {ω | 1 ≤ N ω} := Set.ext fun ω ↦ by
        simp [Nat.one_le_iff_ne_zero]
      rw [h3]
      exact h2
    have hae : (fun ω ↦ ∑ n ∈ Finset.range (N ω + 1), r n ω) =ᵐ[P] r 0 := by
      filter_upwards [hN0] with ω hω
      simp [hω]
    refine ⟨(hrint 0).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp
  · have hB0 : 0 ≤ B := by
      obtain ⟨ω, hω⟩ := (hB 0).exists
      exact (abs_nonneg _).trans hω
    have hsum : Summable fun n ↦ ∫ ω, |γ ^ n * r n ω| ∂P := by
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun ω ↦ abs_nonneg _)
        (fun n ↦ ?_) ((summable_geometric_of_lt_one hγ0 hγ1).mul_left B)
      have h1 : ∫ ω, |γ ^ n * r n ω| ∂P = γ ^ n * ∫ ω, |r n ω| ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [abs_mul, abs_pow, abs_of_nonneg hγ0]
      have h2 : ∫ ω, |r n ω| ∂P ≤ B := by
        have := integral_mono_ae (hrint n).abs (integrable_const B) (hB n)
        simpa using this
      rw [h1, mul_comm B]
      exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hγ0 n)
    have h := integral_randomTruncation (Δ := fun n ω ↦ γ ^ n * r n ω) hN
      (fun n ↦ (hrint n).const_mul _)
      (fun n ↦ (hind n).comp (φ := fun x ↦ γ ^ n * x) (by fun_prop) measurable_id) hsum
      (fun n ↦ by rw [hG]; positivity)
    have heq : randomTruncation P (fun n ω ↦ γ ^ n * r n ω) N =
        fun ω ↦ ∑ n ∈ Finset.range (N ω + 1), r n ω := by
      ext ω
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hG, mul_div_cancel_left₀ _ (pow_pos hpos n).ne']
    rw [heq] at h
    refine ⟨h.1, ?_⟩
    rw [h.2.2]
    simp only [integral_const_mul]

/-- **For $0 \le \gamma < 1$, almost everywhere strongly measurable rewards $r_n$ bounded almost
surely by a common constant and a random time $N$ independent of each $r_n$ with $P(N \ge n) =
\gamma^n$, the undiscounted sum through $N$ has mean $\sum_n \gamma^n \mathbb E r_n$, and the mean
number of rewards is $1/(1 - \gamma)$.** Let $P$ be a probability measure on $\Omega$, let $0 \le
\gamma < 1$ and $B$ be real, let $r_0, r_1, \dots$ be real random variables, almost everywhere
strongly measurable, with $|r_n| \le B$ almost surely, and let $N : \Omega \to \mathbb N$ be a
measurable function such that $N$ and $r_n$ are independent for every $n$ and $P(N \ge n) =
\gamma^n$ for every $n$, with $\gamma^0 = 1$. Then

1. $\sum_{n=0}^{N} r_n$ is integrable;
2. $\mathbb E \sum_{n=0}^{N} r_n = \sum_n \gamma^n \mathbb E r_n$;
3. $\mathbb E[N + 1] = 1/(1 - \gamma)$.

The law of $N$ models a run that stops after each step with probability $1 - \gamma$, and the sum in
item 2 carries no discount.

Source: the geometric random horizon as a discount is in M. L. Puterman, *Markov Decision Processes:
Discrete Stochastic Dynamic Programming*, 1st ed., Wiley, 1994, Section 5.3. For $0 < \gamma < 1$,
the stopped sum is the randomly truncated estimator applied to $\gamma^n r_n$, in substance as in
C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE models*,
Operations Research 63 (2015), and D. McLeish, *A general method for debiasing a Monte Carlo
estimator*, Monte Carlo Methods and Applications 17 (2011). The case $\gamma = 0$ follows separately
from the stated hypotheses. -/
theorem integral_sum_range_eq_tsum_pow_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → Ω → ℝ} {N : Ω → ℕ} {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hN : Measurable N)
    (hr : ∀ n, AEStronglyMeasurable (r n) P) (hB : ∀ n, ∀ᵐ ω ∂P, |r n ω| ≤ B)
    (hind : ∀ n, IndepFun (r n) N P) (hG : ∀ n, stopTail P N n = γ ^ n) :
    Integrable (fun ω ↦ ∑ n ∈ Finset.range (N ω + 1), r n ω) P ∧
    ∫ ω, ∑ n ∈ Finset.range (N ω + 1), r n ω ∂P = ∑' n, γ ^ n * ∫ ω, r n ω ∂P ∧
    ∫ ω, ((N ω : ℝ) + 1) ∂P = 1 / (1 - γ) := by
  have h := discount_aux hγ0 hγ1 hN hr hB hind hG
  have h1 := discount_aux (r := fun _ _ ↦ (1 : ℝ)) (B := 1) hγ0 hγ1 hN
    (fun _ ↦ aestronglyMeasurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (fun _ ↦ indepFun_const_left _ _) hG
  refine ⟨h.1, h.2, ?_⟩
  have hc : (fun ω ↦ ∑ n ∈ Finset.range (N ω + 1), (1 : ℝ)) = fun ω ↦ (N ω : ℝ) + 1 := by
    ext ω
    simp
  rw [hc] at h1
  rw [h1.2]
  simp [tsum_geometric_of_lt_one hγ0 hγ1]

/-! ### Second moment -/

-- The term of the square of the random truncation for the pair `p`, with deterministic terms.
private noncomputable def pairTerm (P : Measure Ω) (Δ : ℕ → ℝ) (N : Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    ℝ :=
  Set.indicator {ω | max p.1 p.2 ≤ N ω}
    (fun _ ↦ Δ p.1 / stopTail P N p.1 * (Δ p.2 / stopTail P N p.2)) ω

-- The square of the random truncation is the finite sum of the pair terms.
private theorem sq_eq_sum_pairTerm (P : Measure Ω) (Δ : ℕ → ℝ) (N : Ω → ℕ) (ω : Ω) :
    randomTruncation P (fun n _ ↦ Δ n) N ω ^ 2 =
      ∑ p ∈ Finset.range (N ω + 1) ×ˢ Finset.range (N ω + 1), pairTerm P Δ N p ω := by
  rw [randomTruncation, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have : ω ∈ {ω | max p.1 p.2 ≤ N ω} :=
    max_le (Nat.lt_succ_iff.1 hp.1) (Nat.lt_succ_iff.1 hp.2)
  rw [pairTerm, Set.indicator_of_mem this]

-- The pair terms vanish outside the finite sum.
private theorem pairTerm_eq_zero (P : Measure Ω) (Δ : ℕ → ℝ) (N : Ω → ℕ) (ω : Ω) (p : ℕ × ℕ)
    (hp : p ∉ Finset.range (N ω + 1) ×ˢ Finset.range (N ω + 1)) : pairTerm P Δ N p ω = 0 := by
  have : ω ∉ {ω | max p.1 p.2 ≤ N ω} := fun h ↦ hp (Finset.mem_product.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_left _ _).trans h)),
      Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_right _ _).trans h))⟩)
  rw [pairTerm, Set.indicator_of_notMem this]

-- `P(N ≥ max(m, n)) / (P(N ≥ m) P(N ≥ n)) = 1 / P(N ≥ min(m, n))`.
private theorem stopTail_max_mul {P : Measure Ω} {N : Ω → ℕ} (hG : ∀ n, 0 < stopTail P N n)
    (x y : ℝ) (p : ℕ × ℕ) :
    stopTail P N (max p.1 p.2) * (x / stopTail P N p.1 * (y / stopTail P N p.2)) =
      x * y / stopTail P N (min p.1 p.2) := by
  have h1 := (hG p.1).ne'
  have h2 := (hG p.2).ne'
  rcases le_total p.1 p.2 with h | h
  · rw [max_eq_right h, min_eq_left h]
    field_simp
  · rw [max_eq_left h, min_eq_right h]
    field_simp

-- The pair terms are integrable, with the integrals of the second-moment formula.
private theorem pairTerm_integrals {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → ℝ}
    {N : Ω → ℕ} (hN : Measurable N) (hG : ∀ n, 0 < stopTail P N n) (p : ℕ × ℕ) :
    Integrable (pairTerm P Δ N p) P ∧
    ∫ ω, pairTerm P Δ N p ω ∂P = Δ p.1 * Δ p.2 / stopTail P N (min p.1 p.2) ∧
    ∫ ω, |pairTerm P Δ N p ω| ∂P = |Δ p.1 * Δ p.2| / stopTail P N (min p.1 p.2) := by
  have hset := measurableSet_le_N hN (max p.1 p.2)
  refine ⟨(integrable_const _).indicator hset, ?_, ?_⟩
  · unfold pairTerm
    rw [integral_indicator_const _ hset, smul_eq_mul]
    exact stopTail_max_mul hG _ _ p
  · have h1 : (fun ω ↦ |pairTerm P Δ N p ω|) = Set.indicator {ω | max p.1 p.2 ≤ N ω}
        (fun _ ↦ |Δ p.1| / stopTail P N p.1 * (|Δ p.2| / stopTail P N p.2)) := by
      ext ω
      by_cases h : ω ∈ {ω | max p.1 p.2 ≤ N ω}
      · rw [pairTerm, Set.indicator_of_mem h, Set.indicator_of_mem h, abs_mul, abs_div, abs_div,
          abs_of_pos (hG p.1), abs_of_pos (hG p.2)]
      · rw [pairTerm, Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero]
    rw [h1, integral_indicator_const _ hset, smul_eq_mul, abs_mul]
    exact stopTail_max_mul hG _ _ p

-- The random truncation with deterministic terms is a measurable function.
private theorem measurable_randomTruncation_det (P : Measure Ω) (Δ : ℕ → ℝ) {N : Ω → ℕ}
    (hN : Measurable N) : Measurable (randomTruncation P (fun n _ ↦ Δ n) N) :=
  (measurable_of_countable fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), Δ n / stopTail P N n).comp hN

/-- **For deterministic terms $\Delta_n$ and a random time $N$ with $P(N \ge n) > 0$ for every $n$,
the square of the sum stopped at $N$ with each term divided by $P(N \ge n)$ is integrable with mean
$\sum_{m, n} \Delta_m \Delta_n / P(N \ge \min(m, n))$, when
$\sum_{m, n} |\Delta_m \Delta_n| / P(N \ge \min(m, n)) < \infty$.** Let $P$ be a probability measure
on $\Omega$, let $\Delta_0, \Delta_1, \dots$ be real numbers, and let $N : \Omega \to \mathbb N$ be
a measurable function with $G(n) = P(N \ge n) > 0$ for every $n$ and
$\sum_{(m, n) \in \mathbb N^2} |\Delta_m \Delta_n| / G(\min(m, n)) < \infty$. Let
$Z = \sum_{n=0}^{N} \Delta_n / G(n)$. Then $Z^2$ is integrable and
$$\mathbb E Z^2 = \sum_{(m, n) \in \mathbb N^2} \frac{\Delta_m \Delta_n}{G(\min(m, n))}.$$

Source: in substance C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence
for SDE models*, Operations Research 63 (2015), and D. McLeish, *A general method for debiasing a
Monte Carlo estimator*, Monte Carlo Methods and Applications 17 (2011). -/
theorem integral_sq_randomTruncation {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → ℝ}
    {N : Ω → ℕ} (hN : Measurable N) (hG : ∀ n, 0 < stopTail P N n)
    (hsum : Summable fun p : ℕ × ℕ ↦ |Δ p.1 * Δ p.2| / stopTail P N (min p.1 p.2)) :
    Integrable (fun ω ↦ randomTruncation P (fun n _ ↦ Δ n) N ω ^ 2) P ∧
    ∫ ω, randomTruncation P (fun n _ ↦ Δ n) N ω ^ 2 ∂P =
      ∑' p : ℕ × ℕ, Δ p.1 * Δ p.2 / stopTail P N (min p.1 p.2) := by
  have h := integrable_of_finite_sums (F := pairTerm P Δ N)
    ((measurable_randomTruncation_det P Δ hN).pow_const 2).aestronglyMeasurable
    (fun p ↦ (pairTerm_integrals hN hG p).1)
    (by simpa only [(pairTerm_integrals hN hG _).2.2] using hsum)
    (fun ω ↦ Finset.range (N ω + 1) ×ˢ Finset.range (N ω + 1))
    (sq_eq_sum_pairTerm P Δ N) (pairTerm_eq_zero P Δ N)
  refine ⟨h.1, ?_⟩
  rw [h.2.2]
  simp only [(pairTerm_integrals hN hG _).2.1]

/-! ### Geometric stopping -/

-- The pairs `(m, n)` split into those with `m < n`, those with `n < m` and the diagonal.
private def pairSplitFun : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ℕ) → ℕ × ℕ :=
  Sum.elim (fun q ↦ (q.1, q.1 + q.2 + 1)) (Sum.elim (fun q ↦ (q.1 + q.2 + 1, q.1)) fun k ↦ (k, k))

-- The splitting of the pairs is a bijection.
private theorem pairSplitFun_bijective : Function.Bijective pairSplitFun := by
  constructor
  · rintro (⟨m, j⟩ | ⟨m, j⟩ | k) (⟨m', j'⟩ | ⟨m', j'⟩ | k') h <;>
      simp only [pairSplitFun, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
      first | omega | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]; omega)
  · rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | h | h
    · refine ⟨Sum.inl (a, b - a - 1), ?_⟩
      change (a, a + (b - a - 1) + 1) = (a, b)
      rw [Prod.mk.injEq]
      omega
    · refine ⟨Sum.inr (Sum.inr a), ?_⟩
      change (a, a) = (a, b)
      rw [h]
    · refine ⟨Sum.inr (Sum.inl (b, a - b - 1)), ?_⟩
      change (b + (a - b - 1) + 1, b) = (a, b)
      rw [Prod.mk.injEq]
      omega

-- The splitting of the pairs as an equivalence.
private noncomputable def pairSplit : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ℕ) ≃ ℕ × ℕ :=
  Equiv.ofBijective pairSplitFun pairSplitFun_bijective

-- `∑_{m, n} γ^(m + n) / ρ^min(m, n) = (1 + γ) / (1 - γ) / (1 - γ² / ρ)` for `γ² < ρ` and `γ < 1`.
private theorem hasSum_pow_div_pow_min {γ ρ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : γ ^ 2 < ρ) :
    HasSum (fun p : ℕ × ℕ ↦ γ ^ (p.1 + p.2) / ρ ^ (min p.1 p.2))
      ((1 + γ) / (1 - γ) / (1 - γ ^ 2 / ρ)) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (sq_nonneg γ) hρ
  set q := γ ^ 2 / ρ with hq
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg γ) hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).2 hρ
  have hgq := hasSum_geometric_of_lt_one hq0 hq1
  have hgγ := (hasSum_geometric_of_lt_one hγ0 hγ1).mul_left γ
  have hoff : HasSum (fun x : ℕ × ℕ ↦ q ^ x.1 * (γ * γ ^ x.2)) ((1 - q)⁻¹ * (γ * (1 - γ)⁻¹)) :=
    hgq.mul hgγ (hgq.summable.mul_of_nonneg hgγ.summable (fun n ↦ pow_nonneg hq0 n)
      (fun n ↦ mul_nonneg hγ0 (pow_nonneg hγ0 n)))
  set g : ℕ × ℕ → ℝ := fun p ↦ γ ^ (p.1 + p.2) / ρ ^ (min p.1 p.2) with hg
  have h1 : (g ∘ pairSplit) ∘ Sum.inl = fun x : ℕ × ℕ ↦ q ^ x.1 * (γ * γ ^ x.2) := by
    funext x
    simp only [Function.comp, pairSplit, Equiv.ofBijective_apply, pairSplitFun, Sum.elim_inl, hg,
      hq]
    rw [min_eq_left (by omega), div_pow]
    field_simp
    ring
  have h2 : ((g ∘ pairSplit) ∘ Sum.inr) ∘ Sum.inl = fun x : ℕ × ℕ ↦ q ^ x.1 * (γ * γ ^ x.2) := by
    funext x
    simp only [Function.comp, pairSplit, Equiv.ofBijective_apply, pairSplitFun, Sum.elim_inr,
      Sum.elim_inl, hg, hq]
    rw [min_eq_right (by omega), div_pow]
    field_simp
    ring
  have h3 : ((g ∘ pairSplit) ∘ Sum.inr) ∘ Sum.inr = fun k : ℕ ↦ q ^ k := by
    funext k
    simp only [Function.comp, pairSplit, Equiv.ofBijective_apply, pairSplitFun, Sum.elim_inr, hg,
      hq, min_self]
    rw [div_pow]
    ring
  have hall : HasSum (g ∘ pairSplit) ((1 - q)⁻¹ * (γ * (1 - γ)⁻¹) +
      ((1 - q)⁻¹ * (γ * (1 - γ)⁻¹) + (1 - q)⁻¹)) :=
    HasSum.sum (h1 ▸ hoff) (HasSum.sum (h2 ▸ hoff) (h3 ▸ hgq))
  have hval : (1 - q)⁻¹ * (γ * (1 - γ)⁻¹) + ((1 - q)⁻¹ * (γ * (1 - γ)⁻¹) + (1 - q)⁻¹) =
      (1 + γ) / (1 - γ) / (1 - q) := by
    have : (1 - γ) ≠ 0 := by linarith
    have : (1 - q) ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hall
  exact pairSplit.hasSum_iff.1 hall

/-- **For deterministic terms $\gamma^n r_n$ with $\gamma \ge 0$ and real $|r_n| \le 1$, and a
random time $N$ with $P(N \ge n) = \rho^n$ and $\rho < 1$: if $\gamma^2 < \rho$, the square of the
sum stopped at $N$ with each term divided by $P(N \ge n)$ has mean at most $\frac{1 + \gamma}{1 -
\gamma} \cdot \frac{1}{1 - \gamma^2/\rho}$, with equality when every $r_n = 1$; if $0 < \rho \le
\gamma^2$ and every $r_n = 1$, its mean, taken in $[0, \infty]$, is infinite.** Let $P$ be a
probability measure on $\Omega$, let $\gamma \ge 0$ and $\rho < 1$ be real, let $r_0, r_1, \dots$ be
real numbers with $|r_n| \le 1$, and let $N : \Omega \to \mathbb N$ be a measurable function with
$P(N \ge n) = \rho^n$ for every $n$. Let $Z = \sum_{n=0}^{N} \gamma^n r_n / \rho^n$, with
$\gamma^0 = \rho^0 = 1$ and $x / 0 = 0$. Then

1. if $\gamma^2 < \rho$, then $Z^2$ is integrable,
   $\mathbb E Z^2 \le \frac{1 + \gamma}{1 - \gamma} \cdot \frac{1}{1 - \gamma^2/\rho}$, and equality
   holds when $r_n = 1$ for every $n$;
2. if $0 < \rho \le \gamma^2$ and $r_n = 1$ for every $n$, then $\mathbb E Z^2 = \infty$: the
   integral of $Z^2$, taken in $[0, \infty]$, is $\infty$.

With all rewards $1$, the second moment is finite for $\rho > \gamma^2$ and the extended second
moment is infinite for $0 < \rho \le \gamma^2$.

Source: the second-moment formula and the dependence of finiteness on the law of $N$ are in
substance in C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE
models*, Operations Research 63 (2015), and D. McLeish, *A general method for debiasing a Monte
Carlo estimator*, Monte Carlo Methods and Applications 17 (2011). The displayed algebraic
simplification for deterministic geometric terms is derived here. -/
theorem integral_sq_randomTruncation_geometric {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → ℕ} (hN : Measurable N) {γ ρ : ℝ} (hγ0 : 0 ≤ γ) (hρ1 : ρ < 1)
    (hG : ∀ n, stopTail P N n = ρ ^ n) {r : ℕ → ℝ} (hr : ∀ n, |r n| ≤ 1) :
    (γ ^ 2 < ρ →
      Integrable (fun ω ↦ randomTruncation P (fun n _ ↦ γ ^ n * r n) N ω ^ 2) P ∧
      ∫ ω, randomTruncation P (fun n _ ↦ γ ^ n * r n) N ω ^ 2 ∂P ≤
        (1 + γ) / (1 - γ) / (1 - γ ^ 2 / ρ) ∧
      ((∀ n, r n = 1) → ∫ ω, randomTruncation P (fun n _ ↦ γ ^ n * r n) N ω ^ 2 ∂P =
        (1 + γ) / (1 - γ) / (1 - γ ^ 2 / ρ))) ∧
    (0 < ρ → ρ ≤ γ ^ 2 → (∀ n, r n = 1) →
      ∫⁻ ω, ENNReal.ofReal (randomTruncation P (fun n _ ↦ γ ^ n * r n) N ω ^ 2) ∂P = ⊤) := by
  constructor
  · intro hρ
    have hρ0 : 0 < ρ := lt_of_le_of_lt (sq_nonneg γ) hρ
    have hγ1 : γ < 1 := by nlinarith
    have hG' : ∀ n, 0 < stopTail P N n := fun n ↦ by rw [hG]; positivity
    have hg := hasSum_pow_div_pow_min hγ0 hγ1 hρ
    have hfle : ∀ p : ℕ × ℕ, |γ ^ p.1 * r p.1 * (γ ^ p.2 * r p.2)| / stopTail P N (min p.1 p.2)
        ≤ γ ^ (p.1 + p.2) / ρ ^ (min p.1 p.2) := by
      intro p
      rw [hG]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hγ0, pow_add]
      have h1 := hr p.1
      have h2 := hr p.2
      have h3 := pow_nonneg hγ0 p.1
      have h4 := pow_nonneg hγ0 p.2
      calc γ ^ p.1 * |r p.1| * (γ ^ p.2 * |r p.2|)
          ≤ γ ^ p.1 * 1 * (γ ^ p.2 * 1) := by gcongr
        _ = γ ^ p.1 * γ ^ p.2 := by ring
    have hsum : Summable fun p : ℕ × ℕ ↦
        |γ ^ p.1 * r p.1 * (γ ^ p.2 * r p.2)| / stopTail P N (min p.1 p.2) :=
      Summable.of_nonneg_of_le (fun p ↦ div_nonneg (abs_nonneg _) (hG' _).le) hfle hg.summable
    have h3 := integral_sq_randomTruncation (Δ := fun n ↦ γ ^ n * r n) hN hG' hsum
    have hfsum : Summable fun p : ℕ × ℕ ↦
        γ ^ p.1 * r p.1 * (γ ^ p.2 * r p.2) / stopTail P N (min p.1 p.2) := by
      refine Summable.of_abs ?_
      simpa only [abs_div, abs_of_pos (hG' _)] using hsum
    refine ⟨h3.1, ?_, fun h1 ↦ ?_⟩
    · rw [h3.2, ← hg.tsum_eq]
      refine hfsum.tsum_le_tsum (fun p ↦ ?_) hg.summable
      exact (div_le_div_of_nonneg_right (le_abs_self _) (hG' _).le).trans (hfle p)
    · rw [h3.2, ← hg.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      simp only [h1, mul_one, hG, pow_add]
  · intro hρ0 hρ h1
    have hG' : ∀ n, 0 < stopTail P N n := fun n ↦ by rw [hG]; positivity
    set Δ : ℕ → ℝ := fun n ↦ γ ^ n * r n with hΔ
    have hnn : ∀ p ω, 0 ≤ pairTerm P Δ N p ω := by
      intro p ω
      unfold pairTerm
      refine Set.indicator_nonneg (fun ω _ ↦ ?_) ω
      simp only [hΔ, h1, mul_one]
      refine mul_nonneg (div_nonneg (pow_nonneg hγ0 _) (hG' _).le)
        (div_nonneg (pow_nonneg hγ0 _) (hG' _).le)
    have hsplit : ∀ ω, ENNReal.ofReal (randomTruncation P (fun n _ ↦ Δ n) N ω ^ 2) =
        ∑' p, ENNReal.ofReal (pairTerm P Δ N p ω) := by
      intro ω
      rw [sq_eq_sum_pairTerm, ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hnn p ω,
        tsum_eq_sum fun p hp ↦ by rw [pairTerm_eq_zero P Δ N ω p hp, ENNReal.ofReal_zero]]
    have hlin : ∀ p, ∫⁻ ω, ENNReal.ofReal (pairTerm P Δ N p ω) ∂P =
        ENNReal.ofReal (Δ p.1 * Δ p.2 / stopTail P N (min p.1 p.2)) := by
      intro p
      rw [← (pairTerm_integrals hN hG' p).2.1, ofReal_integral_eq_lintegral_ofReal
        (pairTerm_integrals hN hG' p).1 (ae_of_all _ (hnn p))]
    change ∫⁻ ω, ENNReal.ofReal (randomTruncation P (fun n _ ↦ Δ n) N ω ^ 2) ∂P = ⊤
    rw [lintegral_congr fun ω ↦ hsplit ω,
      lintegral_tsum fun p ↦ (pairTerm_integrals hN hG' p).1.1.aemeasurable.ennreal_ofReal]
    simp only [hlin]
    refine eq_top_iff.2 ?_
    have hdiag : ∀ k : ℕ, 1 ≤ ENNReal.ofReal (Δ (k, k).1 * Δ (k, k).2 /
        stopTail P N (min (k, k).1 (k, k).2)) := by
      intro k
      rw [ENNReal.one_le_ofReal]
      simp only [hΔ, h1, mul_one, min_self, hG]
      have hq : 1 ≤ γ ^ 2 / ρ := (one_le_div hρ0).2 hρ
      calc (1 : ℝ) ≤ (γ ^ 2 / ρ) ^ k := one_le_pow₀ hq
        _ = γ ^ k * γ ^ k / ρ ^ k := by rw [div_pow, ← pow_mul, mul_comm 2 k, pow_mul']; ring
    calc ⊤ = ∑' _k : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Δ (k, k).1 * Δ (k, k).2 /
          stopTail P N (min (k, k).1 (k, k).2)) := tsum_le_tsum hdiag
      _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal (Δ p.1 * Δ p.2 / stopTail P N (min p.1 p.2)) :=
          tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ (k, k))
            (fun a b h ↦ (Prod.mk.inj h).1)
            (fun p : ℕ × ℕ ↦ ENNReal.ofReal (Δ p.1 * Δ p.2 / stopTail P N (min p.1 p.2)))

end MathlibExt.Probability.RandomTruncation
