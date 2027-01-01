/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MonteCarloRate
public import MathlibExt.Probability.Statistics.UncorrelatedSumVariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The noise of training runs and the error bar of a test

Two training methods are compared by training each of them once and giving the two trained models
the same $Q$ items, for instance the questions of a test. For $Q\ge2$, the estimated squared
standard error from the item differences has expectation $\tau^2/Q$ in the model below. Does a
larger test make the conclusion about the methods safer?

On a probability space, the difference of the two models on item $q$ in the pair of runs $r$ is
$D_{r,q} = \Delta + A_r + E_{r,q}$. Here $\Delta$ is the difference of the two methods, $A_r$ the
effect of the pair of runs $r$, with mean $0$ and variance $\alpha \ge 0$, and $E_{r,q}$ the noise
of item $q$ in that pair, with mean $0$ and variance $\tau^2$, any two of these variables being
uncorrelated. 
There are $S \ge 1$ pairs of runs and $Q \ge 1$ items; $\bar D_r$ is the mean of the $Q$ differences
of the pair $r$ and $\bar D$ the mean of the $S$ run means. For $Q\ge2$ the usual error bar denotes
the estimated squared standard error $s_r^2/Q$, where $s_r^2$ is the sample variance of the
differences with denominator $Q-1$.

* `RunModel`: the second moments of the run effects $A_r$ and of the item noises $E_{r,q}$.
* `runDiff`, `runMean`, `overallMean`: the differences $D_{r,q}$, the run means $\bar D_r$ and the
  overall mean $\bar D$.
* `itemErrorBar`, `runErrorBar`: the usual error bar $s_r^2/Q$ of a pair of runs and the error bar
  $s^2/S$ from the $S$ run means.
* `more_items_leave_run_noise`: in the run model, $\operatorname{Var} \bar D_r = \alpha + \tau^2/Q$
  and $\operatorname{Var} \bar D = \alpha/S + \tau^2/(SQ)$, which for one pair of runs is at least
  $\alpha$ for every $Q$.
* `item_error_bar_misses_runs`: in the run model with $Q \ge 2$, the usual error bar has the mean
  $\tau^2/Q$, while $\operatorname{Var} \bar D_r = (1 + Q\alpha/\tau^2)\,\tau^2/Q$ for $\tau^2 > 0$.
* `false_discovery_probability`: for one pair of runs, jointly independent normal variables,
  $\tau^2 > 0$ known and $\Delta = 0$, the test with the threshold $z\tau/\sqrt Q$, $z > 0$, calls a
  difference with the probability $2(1 - \Phi(z/\sqrt{1 + Q\alpha/\tau^2}))$.
* `false_discoveries_grow_with_items`: for $\alpha, \tau^2, z > 0$ the probability is strictly
  increasing in $Q$ and tends to $1$.
* `run_error_bar_is_unbiased`: in the run model with $S \ge 2$, the error bar $s^2/S$ from the run
  means has the mean $\operatorname{Var} \bar D$.

**Reading.** For one pair of runs and $Q\ge2$, the usual error bar has the mean $\tau^2/Q$, which
does not involve $\alpha$, while for $\tau^2 > 0$ the run mean has the variance $(1 +
Q\alpha/\tau^2)\,\tau^2/Q$; with one pair of runs the variance of $\bar D$ is at least $\alpha$ for
every $Q$. For one pair of runs, jointly independent normal variables with $\alpha > 0$ and
$\tau^2 > 0$ known, and no difference between the methods, the test at the threshold $z\tau/\sqrt Q$
with $z > 0$ calls a difference with a probability that increases strictly with $Q$ and tends to
$1$. In the run model with $S \ge 2$ pairs of runs, the error bar $s^2/S$ from the $S$ run means has
the mean $\operatorname{Var} \bar D$.

**Not claimed:** runs or items that are dependent in another way, scores of $0$ and $1$ beyond their
second moments, the $t$ law for few runs, and how many runs are needed.

## References

* H. Scheffé, *The Analysis of Variance*, Wiley, New York, 1959: the balanced one-way random-effects
  model and its expected mean squares.
* S. R. Searle, G. Casella and C. E. McCulloch, *Variance Components*, Wiley, New York, 1992: the
  same model and identities.
* R. L. Brennan, *Generalizability Theory*, Springer, New York, 2001.
* L. J. Cronbach, G. C. Gleser, H. Nanda and N. Rajaratnam, *The Dependability of Behavioral
  Measurements: Theory of Generalizability for Scores and Profiles*, Wiley, New York, 1972.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.IgnoredRunVariance

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability Filter Topology
open MathlibExt.Probability.Finance.VarianceAnnualization (variance_sum_eq_card_mul_of_uncorrelated)
open MathlibExt.Probability (integral_sample_mean)
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S Q : ℕ}

/-- **The run model.** On a probability space, let $S$ and $Q$ be natural numbers, let $\alpha$ and
$\tau^2$ be real numbers, and let $A_r$ and $E_{r,q}$, for $r < S$ and $q < Q$, be real random
variables. They follow the run model with the variances $\alpha$ and $\tau^2$ when every $A_r$ and
every $E_{r,q}$ has a finite second moment and the mean $0$, $\operatorname{Var} A_r = \alpha$,
$\operatorname{Var} E_{r,q} = \tau^2$, and any two different variables of the family are
uncorrelated. Here $A_r$ is the effect of the pair of runs $r$ and $E_{r,q}$ the noise of item $q$
in that pair. For a general measure the conditions are membership in $L^2$ (including
almost-everywhere strong measurability), zero integrals and the stated diagonal and off-diagonal
covariance identities, without a probability interpretation.

Source: the balanced one-way random-effects model, with the run effects $A_r$ as group effects and
the item noises $E_{r,q}$ as errors, in second-moment form: H. Scheffé, *The Analysis of Variance*,
Wiley, New York, 1959; S. R. Searle, G. Casella and C. E. McCulloch, *Variance Components*, Wiley,
New York, 1992; the Lean form needs only uncorrelated terms, neither normal nor independent ones. -/
structure RunModel (μ : Measure Ω) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ)
    (α τ2 : ℝ) : Prop where
  /-- Every run effect $A_r$ has a finite second moment. -/
  memLp_run : ∀ r, MemLp (A r) 2 μ
  /-- Every item noise $E_{r,q}$ has a finite second moment. -/
  memLp_item : ∀ r q, MemLp (E r q) 2 μ
  /-- Every run effect $A_r$ has the mean $0$. -/
  integral_run : ∀ r, μ[A r] = 0
  /-- Every item noise $E_{r,q}$ has the mean $0$. -/
  integral_item : ∀ r q, μ[E r q] = 0
  /-- The run effects have the variance $\alpha$ and are uncorrelated. -/
  cov_run : ∀ r s, cov[A r, A s; μ] = if r = s then α else 0
  /-- The item noises have the variance $\tau^2$ and are uncorrelated. -/
  cov_item : ∀ r q s p, cov[E r q, E s p; μ] = if r = s ∧ q = p then τ2 else 0
  /-- Every run effect is uncorrelated with every item noise. -/
  cov_run_item : ∀ r s q, cov[A r, E s q; μ] = 0

/-- **The difference on an item.** For a real number $\Delta$ and real functions $A_r$ and $E_{r,q}$
on the same space, the pointwise difference on item $q$ in pair $r$ is $D_{r,q}=\Delta+A_r+E_{r,q}$.

Source: the observation $\Delta + A_r + E_{r,q}$ of the balanced one-way random-effects model, with
the pair of runs $r$ as group: H. Scheffé, *The Analysis of Variance*, Wiley, New York, 1959; S. R.
Searle, G. Casella and C. E. McCulloch, *Variance Components*, Wiley, New York, 1992. -/
noncomputable def runDiff (Δ : ℝ) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ) (r : Fin S)
    (q : Fin Q) (ω : Ω) : ℝ :=
  Δ + A r ω + E r q ω

/-- **The mean of a pair of runs.** For differences $D_{r,q}=\Delta+A_r+E_{r,q}$ the mean of pair
$r$ is $\bar D_r=(\sum_q D_{r,q})/Q$, taken to be zero for $Q=0$.

Source: the group mean of the balanced one-way random-effects model: H. Scheffé, *The Analysis of
Variance*, Wiley, New York, 1959; S. R. Searle, G. Casella and C. E. McCulloch, *Variance
Components*, Wiley, New York, 1992. -/
noncomputable def runMean (Δ : ℝ) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ) (r : Fin S)
    (ω : Ω) : ℝ :=
  sampleMean fun q => runDiff Δ A E r q ω

/-- **The overall mean.** For differences $D_{r,q}=\Delta+A_r+E_{r,q}$, the overall mean is $\bar
D=(\sum_r \bar D_r)/S$ with $\bar D_r=(\sum_q D_{r,q})/Q$. It is zero if $S=0$ or $Q=0$.

Source: the grand mean of the balanced one-way random-effects model: H. Scheffé, *The Analysis of
Variance*, Wiley, New York, 1959; S. R. Searle, G. Casella and C. E. McCulloch, *Variance
Components*, Wiley, New York, 1992. -/
noncomputable def overallMean (Δ : ℝ) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ)
    (ω : Ω) : ℝ :=
  sampleMean fun r => runMean Δ A E r ω

/-- **The usual error bar of a pair of runs.** For $Q\ge2$ differences $D_{r,q}=\Delta+A_r+E_{r,q}$
of pair $r$ with mean $\bar D_r$, the usual estimate of squared standard error is
$\sum_q(D_{r,q}-\bar D_r)^2/(Q(Q-1))$. The formula returns zero for $Q<2$.

Source: introduced here. -/
noncomputable def itemErrorBar (Δ : ℝ) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ)
    (r : Fin S) (ω : Ω) : ℝ :=
  sampleVarUnbiased (fun q => runDiff Δ A E r q ω) / Q

/-- **The error bar from the runs.** For $S\ge2$ pairs and $Q\ge1$ items, write $\bar D_r$ for the
average of $D_{r,q}=\Delta+A_r+E_{r,q}$ over items and $\bar D$ for the average over pairs of these
means. The estimate of squared standard error is $\sum_r(\bar D_r-\bar D)^2/(S(S-1))$. It is zero
for $S<2$ or $Q=0$.

Source: introduced here. -/
noncomputable def runErrorBar (Δ : ℝ) (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ)
    (ω : Ω) : ℝ :=
  sampleVarUnbiased (fun r => runMean Δ A E r ω) / S

-- The run effect plus the mean error of a run: the run mean minus `Δ`.
private noncomputable def centred (A : Fin S → Ω → ℝ) (E : Fin S → Fin Q → Ω → ℝ) (r : Fin S)
    (ω : Ω) : ℝ :=
  A r ω + (Q : ℝ)⁻¹ * ∑ q, E r q ω

-- The centred run mean is square integrable.
private theorem memLp_centred {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ} {α τ2 : ℝ}
    (h : RunModel μ A E α τ2) (r : Fin S) : MemLp (centred A E r) 2 μ :=
  (h.memLp_run r).add ((memLp_finsetSum _ fun q _ => h.memLp_item r q).const_mul _)

-- The covariance of two sums of two terms.
private theorem cov_add_add [IsFiniteMeasure μ] {X Y Z W : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) :
    cov[fun ω => X ω + Y ω, fun ω => Z ω + W ω; μ] =
      cov[X, Z; μ] + cov[X, W; μ] + (cov[Y, Z; μ] + cov[Y, W; μ]) := by
  rw [show (fun ω => X ω + Y ω) = X + Y from rfl, show (fun ω => Z ω + W ω) = Z + W from rfl,
    covariance_add_left hX hY (hZ.add hW), covariance_add_right hX hZ hW,
    covariance_add_right hY hZ hW]

-- The covariances of the centred run means.
private theorem cov_centred [IsFiniteMeasure μ] {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ}
    {α τ2 : ℝ} (h : RunModel μ A E α τ2) (hQ : 0 < Q) (r s : Fin S) :
    cov[centred A E r, centred A E s; μ] = if r = s then α + τ2 / Q else 0 := by
  have hsum : ∀ r, MemLp (fun ω => ∑ q, E r q ω) 2 μ :=
    fun r => memLp_finsetSum _ fun q _ => h.memLp_item r q
  unfold centred
  rw [cov_add_add (h.memLp_run r) ((hsum r).const_mul _) (h.memLp_run s) ((hsum s).const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, covariance_fun_sum_right (fun q => h.memLp_item s q)
      (h.memLp_run r),
    covariance_fun_sum_left (fun q => h.memLp_item r q) (h.memLp_run s),
    covariance_fun_sum_fun_sum (fun q => h.memLp_item r q) (fun q => h.memLp_item s q),
    h.cov_run]
  simp_rw [covariance_comm (E r _) (A s), h.cov_run_item, h.cov_item]
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  by_cases hrs : r = s
  · subst hrs
    simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    field_simp
    ring
  · simp [hrs]

-- The mean of the centred run mean is `0`.
private theorem integral_centred [IsFiniteMeasure μ] {A : Fin S → Ω → ℝ}
    {E : Fin S → Fin Q → Ω → ℝ} {α τ2 : ℝ} (h : RunModel μ A E α τ2) (r : Fin S) :
    μ[centred A E r] = 0 := by
  unfold centred
  rw [integral_add ((h.memLp_run r).integrable one_le_two)
      ((((memLp_finsetSum _ fun q _ => h.memLp_item r q)).const_mul _).integrable one_le_two),
    integral_const_mul, integral_finsetSum _ fun q _ => (h.memLp_item r q).integrable one_le_two]
  simp [h.integral_run, h.integral_item]

omit [MeasurableSpace Ω] in
-- A run mean is `Δ` plus the centred run mean.
private theorem runMean_eq {Δ : ℝ} {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ} (hQ : 0 < Q)
    (r : Fin S) : runMean Δ A E r = fun ω => Δ + centred A E r ω := by
  funext ω
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [runMean, runDiff, centred, sampleMean_eq_sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit [MeasurableSpace Ω] in
-- The overall mean is `Δ` plus the mean of the centred run means.
private theorem overallMean_eq {Δ : ℝ} {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ}
    (hS : 0 < S) (hQ : 0 < Q) :
    overallMean Δ A E = fun ω => Δ + (S : ℝ)⁻¹ * ∑ r, centred A E r ω := by
  funext ω
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [overallMean, runMean_eq hQ, sampleMean_eq_sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The sum of squared deviations from the sample mean, against another centre `m`.
private theorem sum_sq_sub_sampleMean {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (m : ℝ) :
    ∑ i, (x i - sampleMean x) ^ 2 =
      ∑ i, (x i - m) ^ 2 - (Fintype.card ι : ℝ) * (sampleMean x - m) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ i, (x i - m) = (Fintype.card ι : ℝ) * (sampleMean x - m) := by
    rw [Finset.sum_sub_distrib, sampleMean_eq_sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  calc ∑ i, (x i - sampleMean x) ^ 2
      = ∑ i, ((x i - m) ^ 2 - 2 * (sampleMean x - m) * (x i - m) + (sampleMean x - m) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i, (x i - m) ^ 2 - 2 * (sampleMean x - m) * ∑ i, (x i - m) +
          (Fintype.card ι : ℝ) * (sampleMean x - m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
        rw [hsum]
        ring

-- The unbiased sample variance of uncorrelated variables with a common mean and variance has
-- this variance as its mean.
private theorem integral_sampleVarUnbiased_of_uncorrelated [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] {X : ι → Ω → ℝ} {m σ2 : ℝ} (hn : 2 ≤ Fintype.card ι)
    (hX : ∀ i, MemLp (X i) 2 μ) (hm : ∀ i, μ[X i] = m)
    (hcov : ∀ i j, i ≠ j → cov[X i, X j; μ] = 0) (hvar : ∀ i, Var[X i; μ] = σ2) :
    μ[fun ω => sampleVarUnbiased fun i => X i ω] = σ2 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn1 : n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
    linarith
  have hn0 : n ≠ 0 := by
    have : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
    linarith
  set M : Ω → ℝ := fun ω => (∑ i, X i ω) / n with hM
  have hMmem : MemLp M 2 μ := by
    simp only [hM, div_eq_inv_mul]
    exact (memLp_finsetSum _ fun i _ => hX i).const_mul _
  have hMmean : μ[M] = m := integral_sample_mean
    (fun i => (hX i).integrable one_le_two) hm
  have hMvar : Var[M; μ] = σ2 / n := by
    have hsum := variance_sum_eq_card_mul_of_uncorrelated
      hX hvar hcov
    rw [show M = fun ω => n⁻¹ * ∑ i, X i ω by funext ω; simp only [hM]; ring,
      variance_const_mul, hsum, ← hn_def]
    field_simp
  have hpt : ∀ ω, sampleVarUnbiased (fun i => X i ω) =
      (∑ i, (X i ω - m) ^ 2 - n * (M ω - m) ^ 2) / (n - 1) := by
    intro ω
    rw [sampleVarUnbiased_eq_sum_div, sum_sq_sub_sampleMean _ m, sampleMean_eq_sum_div]
  have hint : ∀ i, Integrable (fun ω => (X i ω - m) ^ 2) μ :=
    fun i => ((hX i).sub (memLp_const m)).integrable_sq
  have hMint : Integrable (fun ω => (M ω - m) ^ 2) μ := (hMmem.sub (memLp_const m)).integrable_sq
  have hvarX : ∀ i, μ[fun ω => (X i ω - m) ^ 2] = σ2 := by
    intro i
    rw [← hvar i, variance_eq_integral (hX i).aemeasurable, hm i]
  have hvarM : μ[fun ω => (M ω - m) ^ 2] = σ2 / n := by
    rw [← hMvar, variance_eq_integral hMmem.aemeasurable, hMmean]
  simp_rw [hpt]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ => hint i) (hMint.const_mul n),
    integral_finsetSum _ fun i _ => hint i, integral_const_mul]
  simp only [hvarX, hvarM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hn_def]
  field_simp

-- Shifting the data by a constant leaves the unbiased sample variance unchanged.
private theorem sampleVarUnbiased_const_add {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ)
    (y : ι → ℝ) : sampleVarUnbiased (fun i => c + y i) = sampleVarUnbiased y := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean : sampleMean (fun i => c + y i) = c + sampleMean y := by
    simp only [sampleMean_eq_sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  rw [sampleVarUnbiased_eq_sum_div, sampleVarUnbiased_eq_sum_div, hmean]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **In the run model with the variances $\alpha$ and $\tau^2$, $S \ge 1$ pairs of runs and
$Q \ge 1$ items, every run mean and the overall mean have the mean $\Delta$, a run mean has the
variance $\alpha + \tau^2/Q$ and the overall mean the variance $\alpha/S + \tau^2/(SQ)$, which for
one pair of runs is at least $\alpha$ for every $Q$.** On a probability space, let $S, Q \ge 1$ be
natural numbers and let $A_r$ and $E_{r,q}$, for $r < S$ and $q < Q$, be real random variables with
finite second moments and mean $0$, with $\operatorname{Var} A_r = \alpha$ and
$\operatorname{Var} E_{r,q} = \tau^2$, any two different variables of the family being uncorrelated.
For a real number $\Delta$ let $D_{r,q} = \Delta + A_r + E_{r,q}$ be the difference on item $q$ in
the pair of runs $r$, let $\bar D_r = \frac{1}{Q} \sum_q D_{r,q}$ be the mean of the pair $r$ and
$\bar D = \frac{1}{S} \sum_r \bar D_r$ the overall mean. Then:

1. $E \bar D_r = \Delta$ for every $r$;
2. $E \bar D = \Delta$;
3. $\operatorname{Var} \bar D_r = \alpha + \tau^2/Q$ for every $r$;
4. $\operatorname{Var} \bar D = \alpha/S + \tau^2/(SQ)$;
5. if $S = 1$, then $\operatorname{Var} \bar D \ge \alpha$.

Source: items 1 to 4 are the means $\Delta$ and the variances $\alpha + \tau^2/Q$ of a group mean
and $(\alpha + \tau^2/Q)/S$ of the grand mean in the balanced one-way random-effects model, with the
$S$ pairs of runs as groups and the $Q$ items as observations within a group: H. Scheffé, *The
Analysis of Variance*, Wiley, New York, 1959; S. R. Searle, G. Casella and C. E. McCulloch,
*Variance Components*, Wiley, New York, 1992; the Lean form needs only uncorrelated terms, neither
normal nor independent ones. With the mean $\frac{1}{Q} \sum_q E_{r,q}$ of the item noises of a pair
as residual, items 3 and 4 are also the absolute error variance of generalizability theory for a
crossed person-by-item design with a single person and the $S$ pairs of runs as its items, the case
of a single person of the theorem variance_absolute_relative_errors: R. L. Brennan,
*Generalizability Theory*, Springer, New York, 2001; L. J. Cronbach, G. C. Gleser, H. Nanda and N.
Rajaratnam, *The Dependability of Behavioral Measurements: Theory of Generalizability for Scores and
Profiles*, Wiley, New York, 1972. Derived here: item 5, with its proof. -/
theorem more_items_leave_run_noise [IsProbabilityMeasure μ] {Δ α τ2 : ℝ}
    {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ} (h : RunModel μ A E α τ2) (hS : 0 < S)
    (hQ : 0 < Q) :
    (∀ r, μ[runMean Δ A E r] = Δ) ∧ μ[overallMean Δ A E] = Δ ∧
    (∀ r, Var[runMean Δ A E r; μ] = α + τ2 / Q) ∧
    Var[overallMean Δ A E; μ] = α / S + τ2 / (S * Q) ∧
    (S = 1 → α ≤ Var[overallMean Δ A E; μ]) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hvarC : ∀ r, Var[centred A E r; μ] = α + τ2 / Q := fun r => by
    rw [← covariance_self (memLp_centred h r).aemeasurable, cov_centred h hQ, ite_eq_left rfl]
  have hint : ∀ r, Integrable (centred A E r) μ :=
    fun r => (memLp_centred h r).integrable one_le_two
  have hsumMem : MemLp (fun ω => ∑ r, centred A E r ω) 2 μ :=
    memLp_finsetSum _ fun r _ => memLp_centred h r
  have hvarO : Var[overallMean Δ A E; μ] = α / S + τ2 / (S * Q) := by
    rw [overallMean_eq hS hQ, variance_const_add (hsumMem.const_mul _).aestronglyMeasurable,
      variance_const_mul,
      variance_sum_eq_card_mul_of_uncorrelated
        (memLp_centred h) hvarC (fun r s hrs => by rw [cov_centred h hQ, ite_eq_right hrs]),
      Fintype.card_fin]
    field_simp
  have hτ : 0 ≤ τ2 := by
    have := h.cov_item ⟨0, hS⟩ ⟨0, hQ⟩ ⟨0, hS⟩ ⟨0, hQ⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, covariance_self (h.memLp_item _ _).aemeasurable] at this
    rw [← this]
    exact variance_nonneg _ _
  refine ⟨fun r => ?_, ?_, fun r => ?_, hvarO, fun h1 => ?_⟩
  · rw [runMean_eq hQ, integral_add (integrable_const Δ) (hint r), integral_centred h r]
    simp
  · rw [overallMean_eq hS hQ, integral_add (integrable_const Δ)
      ((integrable_finsetSum _ fun r _ => hint r).const_mul _), integral_const_mul,
      integral_finsetSum _ fun r _ => hint r]
    simp [integral_centred h]
  · rw [runMean_eq hQ, variance_const_add (memLp_centred h r).aestronglyMeasurable, hvarC]
  · rw [hvarO, h1]
    simp only [Nat.cast_one, div_one, one_mul]
    have : 0 ≤ τ2 / Q := div_nonneg hτ (Nat.cast_nonneg Q)
    linarith

/-- **In the run model with the variances $\alpha$ and $\tau^2$, $Q \ge 2$ items and any pair of
runs $r$, the usual error bar $s_r^2/Q$ of the pair, computed from its $Q$ differences as if they
were independent with a common mean, has the mean $\tau^2/Q$, while for $\tau^2 > 0$ the run mean
$\bar D_r$ has the variance $(1 + Q\alpha/\tau^2)\,\tau^2/Q$.** On a probability space, let $S \ge
1$ and $Q \ge 2$ be natural numbers and let $A_r$ and $E_{r,q}$, for $r < S$ and $q < Q$, be real
random variables with finite second moments and mean $0$, with $\operatorname{Var} A_r = \alpha$ and
$\operatorname{Var} E_{r,q} = \tau^2$, any two different variables of the family being uncorrelated.
For a real number $\Delta$ let $D_{r,q} = \Delta + A_r + E_{r,q}$ be the difference on item $q$ in
the pair of runs $r$, let $\bar D_r = \frac{1}{Q} \sum_q D_{r,q}$ be the mean of the pair $r$ and
$\bar D = \frac{1}{S} \sum_r \bar D_r$ the overall mean. Let $s_r^2=\frac{1}{Q-1}\sum_q(D_{r,q}-\bar
D_r)^2$ be the sample variance of the $Q$ differences of pair $r$. Then:

1. $E[s_r^2/Q] = \tau^2/Q$;
2. if $\tau^2 > 0$, then $\operatorname{Var} \bar D_r = (1 + Q\alpha/\tau^2)\,\tau^2/Q$.

Source: item 1 is the expected within-group mean square, $E \sum_q (D_{r,q} - \bar D_r)^2 = (Q -
1)\tau^2$, and item 2 the variance $\alpha + \tau^2/Q$ of a group mean, written as a multiple of
$\tau^2/Q$, of the balanced one-way random-effects model with the pairs of runs as groups and the
items as observations within a group: H. Scheffé, *The Analysis of Variance*, Wiley, New York, 1959;
S. R. Searle, G. Casella and C. E. McCulloch, *Variance Components*, Wiley, New York, 1992; the Lean
form needs only uncorrelated terms, neither normal nor independent ones. Item 2 is also the absolute
error variance of generalizability theory for a single item in the crossed design, with a pair of
runs as the item and the mean of its item noises as residual: R. L. Brennan, *Generalizability
Theory*, Springer, New York, 2001; L. J. Cronbach, G. C. Gleser, H. Nanda and N. Rajaratnam, *The
Dependability of Behavioral Measurements: Theory of Generalizability for Scores and Profiles*,
Wiley, New York, 1972. -/
theorem item_error_bar_misses_runs [IsProbabilityMeasure μ] {Δ α τ2 : ℝ}
    {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ} (h : RunModel μ A E α τ2) (hQ : 2 ≤ Q)
    (r : Fin S) :
    μ[itemErrorBar Δ A E r] = τ2 / Q ∧
    (0 < τ2 → Var[runMean Δ A E r; μ] = (1 + Q * α / τ2) * (τ2 / Q)) := by
  have hQ0 : 0 < Q := by omega
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hne : Nonempty (Fin Q) := ⟨⟨0, hQ0⟩⟩
  have hS : 0 < S := Fin.pos r
  refine ⟨?_, fun hτ => ?_⟩
  · have hbar : itemErrorBar Δ A E r =
        fun ω => (sampleVarUnbiased fun q => E r q ω) / Q := by
      funext ω
      simp only [itemErrorBar, runDiff]
      rw [sampleVarUnbiased_const_add (Δ + A r ω) (fun q => E r q ω)]
    rw [hbar, integral_div, integral_sampleVarUnbiased_of_uncorrelated (by simpa using hQ)
      (h.memLp_item r) (h.integral_item r)
      (fun q p hqp => by rw [h.cov_item, ite_eq_right (fun hh => hqp hh.2)])
      (fun q => by
        rw [← covariance_self (h.memLp_item r q).aemeasurable, h.cov_item, ite_eq_left ⟨rfl, rfl⟩])]
  · rw [((more_items_leave_run_noise (Δ := Δ) h hS hQ0).2.2.1 r)]
    field_simp
    ring

-- The two-sided tail of the standard normal law.
private theorem gaussian_two_sided_tail {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t < |x|} = 2 * (1 - cdf (gaussianReal 0 1) t) := by
  have hset : {x : ℝ | t < |x|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro h
      rcases le_or_gt 0 x with hx | hx
      · left
        rwa [abs_of_nonneg hx] at h
      · right
        rw [abs_of_neg hx] at h
        linarith
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self x)
      · rw [abs_of_neg (by linarith)]
        linarith
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2
    linarith
  have hsymm : (gaussianReal 0 1).real (Set.Iio (-t)) = (gaussianReal 0 1).real (Set.Ioi t) := by
    have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-t) = Set.Ioi t := by
      ext x
      simp
    rw [← hmap, map_measureReal_apply measurable_neg measurableSet_Iio, hpre, hmap]
  have hIoi : (gaussianReal 0 1).real (Set.Ioi t) = 1 - cdf (gaussianReal 0 1) t := by
    rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hset, measureReal_union hdisj measurableSet_Iio, hsymm, hIoi]
  ring

-- The standard normal distribution function is `1/2` at `0`.
private theorem cdf_gaussian_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := gaussian_two_sided_tail (le_refl (0 : ℝ))
  have hset : {x : ℝ | 0 < |x|} = {0}ᶜ := by
    ext x
    simp [abs_pos]
  rw [hset, measureReal_compl (measurableSet_singleton 0), probReal_univ, measureReal_def,
    measure_singleton, ENNReal.toReal_zero] at h
  linarith

-- The standard normal distribution function is strictly increasing.
private theorem cdf_gaussian_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
  intro a b hab
  have hpos : (gaussianReal 0 1) (Set.Ioc a b) ≠ 0 := by
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  have h := (cdf (gaussianReal 0 1)).measure_Ioc a b
  rw [measure_cdf] at h
  rw [h, Ne, ENNReal.ofReal_eq_zero, not_le] at hpos
  linarith

/-- **For one pair of runs, $Q \ge 1$ items, jointly independent normal variables
$A \sim N(0, \alpha)$ and $E_q \sim N(0, \tau^2)$ with $\tau^2 > 0$ known, and no difference between
the methods, the test that calls a difference when $|\bar D| > z\tau/\sqrt Q$, with $z > 0$, calls
one with the probability $2(1 - \Phi(z/\sqrt{1 + Q\alpha/\tau^2}))$, and for $\alpha = 0$ with the
probability $2(1 - \Phi(z))$.** On a probability space, let $\alpha \ge 0$ and $\tau^2 > 0$, let
$Q \ge 1$ be a natural number, and let $A, E_1, \dots, E_Q$ be jointly independent real random
variables, $A$ with the normal law of mean $0$ and variance $\alpha$ and every $E_q$ with the normal
law of mean $0$ and variance $\tau^2$. Let $D_q = A + E_q$ be the difference on item $q$ when the
two methods do not differ ($\Delta = 0$), $\bar D = \frac{1}{Q} \sum_q D_q$ its mean,
$\tau = \sqrt{\tau^2}$, and $\Phi$ the distribution function of the standard normal law. For
$z > 0$:

1. $P(|\bar D| > z\tau/\sqrt Q) = 2(1 - \Phi(z/\sqrt{1 + Q\alpha/\tau^2}))$;
2. if $\alpha = 0$, then $P(|\bar D| > z\tau/\sqrt Q) = 2(1 - \Phi(z))$.

Source: derived here. -/
theorem false_discovery_probability [IsProbabilityMeasure μ] {α τ2 : ℝ≥0}
    {A : Fin 1 → Ω → ℝ} {E : Fin 1 → Fin Q → Ω → ℝ}
    (hind : iIndepFun (fun i : Option (Fin Q) => Option.elim i (A 0) (E 0)) μ)
    (hA : HasLaw (A 0) (gaussianReal 0 α) μ) (hE : ∀ q, HasLaw (E 0 q) (gaussianReal 0 τ2) μ)
    (hτ : 0 < τ2) (hQ : 0 < Q) {z : ℝ} (hz : 0 < z) :
    μ.real {ω | z * √τ2 / √Q < |overallMean 0 A E ω|} =
      2 * (1 - cdf (gaussianReal 0 1) (z / √(1 + Q * α / τ2))) ∧
    (α = 0 → μ.real {ω | z * √τ2 / √Q < |overallMean 0 A E ω|} =
      2 * (1 - cdf (gaussianReal 0 1) z)) := by
  have hτ0 : (0 : ℝ) < τ2 := by exact_mod_cast hτ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set Z : Option (Fin Q) → Ω → ℝ := fun i => Option.elim i (A 0) (E 0) with hZ
  have hlawZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (Option.elim i α fun _ => τ2)) μ := by
    rintro (_ | q)
    · exact hA
    · exact hE q
  have hmemZ : ∀ i, MemLp (Z i) 2 μ :=
    fun i => (hlawZ i).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hvarZ : ∀ i, Var[Z i; μ] = (Option.elim i α fun _ => τ2 : ℝ≥0) := fun i => by
    rw [(hlawZ i).variance_eq, variance_id_gaussianReal]
  have hcovZ : ∀ i j, i ≠ j → cov[Z i, Z j; μ] = 0 :=
    fun i j hij => (hind.indepFun hij).covariance_eq_zero (hmemZ i) (hmemZ j)
  have hmodel : RunModel μ A E α τ2 :=
    { memLp_run := fun r => by rw [Subsingleton.elim r 0]; exact hmemZ none
      memLp_item := fun r q => by rw [Subsingleton.elim r 0]; exact hmemZ (some q)
      integral_run := fun r => by
        rw [Subsingleton.elim r 0, hA.integral_eq, integral_id_gaussianReal]
      integral_item := fun r q => by
        rw [Subsingleton.elim r 0, (hE q).integral_eq, integral_id_gaussianReal]
      cov_run := fun r s => by
        rw [Subsingleton.elim r 0, Subsingleton.elim s 0, ite_eq_left rfl]
        exact (covariance_self (hmemZ none).aemeasurable).trans (hvarZ none)
      cov_item := fun r q s p => by
        rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        by_cases hqp : q = p
        · subst hqp
          rw [ite_eq_left ⟨rfl, rfl⟩]
          exact (covariance_self (hmemZ (some q)).aemeasurable).trans (hvarZ (some q))
        · rw [ite_eq_right (fun hh => hqp hh.2)]
          exact hcovZ (some q) (some p) (by simpa using hqp)
      cov_run_item := fun r s q => by
        rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        exact hcovZ none (some q) (by simp) }
  obtain ⟨-, hmean, -, hvar, -⟩ := more_items_leave_run_noise (Δ := 0) hmodel one_pos hQ
  simp only [Nat.cast_one, div_one, one_mul] at hvar
  -- the overall mean is a sum of independent normal variables
  set c : Option (Fin Q) → ℝ := fun i => Option.elim i 1 fun _ => (Q : ℝ)⁻¹ with hc
  have hYind : iIndepFun (fun i => (fun x => c i * x) ∘ Z i) μ :=
    hind.comp (fun i x => c i * x) (fun i => measurable_const.mul measurable_id)
  have hYg : ∀ i, HasGaussianLaw ((fun x => c i * x) ∘ Z i) μ :=
    fun i => (gaussianReal_const_mul (hlawZ i) (c i)).hasGaussianLaw
  have hX : overallMean 0 A E = fun ω => ∑ i, ((fun x => c i * x) ∘ Z i) ω := by
    rw [overallMean_eq one_pos hQ]
    funext ω
    simp [Fintype.sum_option, centred, Finset.mul_sum, hc, hZ]
  have hGX : HasGaussianLaw (overallMean 0 A E) μ := by
    rw [hX]
    exact hYind.hasGaussianLaw_fun_sum hYg
  have hvpos : 0 < (α : ℝ) + τ2 / Q := by positivity
  set s := √((α : ℝ) + τ2 / Q) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hvpos
  have hlawX : HasLaw (overallMean 0 A E)
      (gaussianReal 0 (Var[overallMean 0 A E; μ]).toNNReal) μ :=
    ⟨hGX.aemeasurable, by rw [hGX.map_eq_gaussianReal, hmean]⟩
  have hpiv := hasLaw_pivot_of_hasLaw_gaussianReal hs0.ne'
    (by rw [hvar, Real.coe_toNNReal _ hvpos.le, hs, Real.sq_sqrt hvpos.le]) hlawX
  set c0 := z * √τ2 / √Q with hc0
  have hset : {ω | c0 < |overallMean 0 A E ω|} =
      (fun ω => (overallMean 0 A E ω - 0) / s) ⁻¹' {x | c0 / s < |x|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sub_zero, abs_div, abs_of_pos hs0]
    exact (div_lt_div_iff_of_pos_right hs0).symm
  have hmeas : MeasurableSet {x : ℝ | c0 / s < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hratio : c0 / s = z / √(1 + Q * α / τ2) := by
    have hsplit : (α : ℝ) + τ2 / Q = τ2 / Q * (1 + Q * α / τ2) := by
      field_simp
      ring
    have h1 : 0 < √(1 + (Q : ℝ) * α / τ2) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < √(τ2 : ℝ) := Real.sqrt_pos.2 hτ0
    have h3 : 0 < √(Q : ℝ) := Real.sqrt_pos.2 hQ0
    rw [hc0, hs, hsplit, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    field_simp
  have hprob : μ.real {ω | c0 < |overallMean 0 A E ω|} =
      2 * (1 - cdf (gaussianReal 0 1) (z / √(1 + Q * α / τ2))) := by
    rw [hset, ← map_measureReal_apply_of_aemeasurable hpiv.aemeasurable hmeas, hpiv.map_eq,
      gaussian_two_sided_tail (div_nonneg (by positivity) hs0.le), hratio]
  refine ⟨hprob, fun hα => ?_⟩
  rw [hprob, hα]
  simp

/-- **For $\alpha,\tau^2,z>0$ and the standard normal distribution function $\Phi$, the expression
$2(1-\Phi(z/\sqrt{1+Q\alpha/\tau^2}))$ increases strictly with $Q\ge0$ and tends to one.** Let
$\Phi$ be the distribution function of the standard normal law and, for a natural number $Q$, let
$p_Q = 2(1 - \Phi(z/\sqrt{1 + Q\alpha/\tau^2}))$. For $Q\ge1$, this is the probability that the
absolute mean of the $Q$ differences $A+E_q$ exceeds $z\sqrt{\tau^2}/\sqrt Q$ for jointly
independent normal variables $A\sim N(0,\alpha)$ and $E_q\sim N(0,\tau^2)$. Then:

1. $p_Q < p_{Q'}$ for all natural numbers $Q < Q'$;
2. $p_Q \to 1$ as $Q \to \infty$.

Source: derived here. -/
theorem false_discoveries_grow_with_items {α τ2 : ℝ} (hα : 0 < α) (hτ : 0 < τ2) {z : ℝ}
    (hz : 0 < z) :
    StrictMono (fun n : ℕ => 2 * (1 - cdf (gaussianReal 0 1) (z / √(1 + n * α / τ2)))) ∧
    Tendsto (fun n : ℕ => 2 * (1 - cdf (gaussianReal 0 1) (z / √(1 + n * α / τ2)))) atTop
      (𝓝 1) := by
  have hr : 0 < α / τ2 := div_pos hα hτ
  have hden : ∀ n : ℕ, 0 < √(1 + n * α / τ2) := fun n =>
    Real.sqrt_pos.2 (by have : 0 ≤ (n : ℝ) * α / τ2 := by positivity
                        linarith)
  refine ⟨fun n m hnm => ?_, ?_⟩
  · have hlt : z / √(1 + m * α / τ2) < z / √(1 + n * α / τ2) := by
      apply div_lt_div_of_pos_left hz (hden n)
      apply Real.sqrt_lt_sqrt (by have : 0 ≤ (n : ℝ) * α / τ2 := by positivity
                                  linarith)
      have : (n : ℝ) < m := by exact_mod_cast hnm
      have : (n : ℝ) * α / τ2 < m * α / τ2 := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_lt_mul_of_pos_right this hr
      linarith
    have := cdf_gaussian_strictMono hlt
    linarith
  · have h1 : Tendsto (fun n : ℕ => 1 + n * α / τ2) atTop atTop := by
      simp_rw [mul_div_assoc]
      exact tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
    have h2 : Tendsto (fun n : ℕ => z / √(1 + n * α / τ2)) atTop (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1),
        Eventually.of_forall fun n => (div_pos hz (hden n)).le⟩
    have h3 := ((cdf (gaussianReal 0 1)).right_continuous 0).tendsto.comp h2
    rw [cdf_gaussian_zero] at h3
    have h4 := (h3.const_sub 1).const_mul 2
    convert h4 using 2
    all_goals norm_num

/-- **In the run model with the variances $\alpha$ and $\tau^2$, $S \ge 2$ pairs of runs and
$Q \ge 1$ items, the error bar $s^2/S$ computed from the $S$ run means has the mean
$\operatorname{Var} \bar D = \alpha/S + \tau^2/(SQ)$.** On a probability space, let $S \ge 2$ and
$Q \ge 1$ be natural numbers and let $A_r$ and $E_{r,q}$, for $r < S$ and $q < Q$, be real random
variables with finite second moments and mean $0$, with $\operatorname{Var} A_r = \alpha$ and
$\operatorname{Var} E_{r,q} = \tau^2$, any two different variables of the family being uncorrelated.
For a real number $\Delta$ let $D_{r,q} = \Delta + A_r + E_{r,q}$ be the difference on item $q$ in
the pair of runs $r$, let $\bar D_r = \frac{1}{Q} \sum_q D_{r,q}$ be the mean of the pair $r$ and
$\bar D = \frac{1}{S} \sum_r \bar D_r$ the overall mean. Let
$s^2 = \frac{1}{S - 1} \sum_r (\bar D_r - \bar D)^2$ be the unbiased sample variance of the $S$ run
means. Then $E[s^2/S] = \operatorname{Var} \bar D$.

Source: this is the expected between-group mean square of the balanced one-way random-effects model
with the $S$ pairs of runs as groups and the $Q$ items as observations within a group, $E \sum_r
(\bar D_r - \bar D)^2 = (S - 1)(\alpha + \tau^2/Q)$, together with $\operatorname{Var} \bar D =
(\alpha + \tau^2/Q)/S$: H. Scheffé, *The Analysis of Variance*, Wiley, New York, 1959; S. R. Searle,
G. Casella and C. E. McCulloch, *Variance Components*, Wiley, New York, 1992; the Lean form needs
only uncorrelated terms, neither normal nor independent ones. -/
theorem run_error_bar_is_unbiased [IsProbabilityMeasure μ] {Δ α τ2 : ℝ}
    {A : Fin S → Ω → ℝ} {E : Fin S → Fin Q → Ω → ℝ} (h : RunModel μ A E α τ2) (hS : 2 ≤ S)
    (hQ : 0 < Q) :
    μ[runErrorBar Δ A E] = Var[overallMean Δ A E; μ] := by
  have hS0 : 0 < S := by omega
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS0.ne'
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  obtain ⟨hmean, -, hvar, hvarO, -⟩ := more_items_leave_run_noise (Δ := Δ) h hS0 hQ
  have hmem : ∀ r, MemLp (runMean Δ A E r) 2 μ := fun r => by
    rw [runMean_eq hQ]
    exact (memLp_const Δ).add (memLp_centred h r)
  have hcov : ∀ r s, r ≠ s → cov[runMean Δ A E r, runMean Δ A E s; μ] = 0 := by
    intro r s hrs
    rw [runMean_eq hQ, runMean_eq hQ,
      covariance_const_add_left ((memLp_centred h r).integrable one_le_two),
      covariance_const_add_right ((memLp_centred h s).integrable one_le_two), cov_centred h hQ,
      ite_eq_right hrs]
  have hbar : runErrorBar Δ A E = fun ω => (sampleVarUnbiased fun r => runMean Δ A E r ω) / S :=
    rfl
  rw [hbar, integral_div, integral_sampleVarUnbiased_of_uncorrelated (by simpa using hS) hmem hmean
    hcov hvar, hvarO]
  field_simp

end MathlibExt.Probability.Statistics.IgnoredRunVariance
