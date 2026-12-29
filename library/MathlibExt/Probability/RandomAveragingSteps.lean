/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.Distributions.Dirichlet
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.DirichletSecondMoment
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Random learning rates and the spread of a posterior

A learner that averages its observations with the steps $1/k$ knows their mean but not how sure it
is. To explore, one usually adds a bonus or keeps a posterior law. Suppose instead that the learner
only draws its learning rates at random. With a start $x_0$, observations $x_1, x_2, \dots$ and
independent random steps $w_1, w_2, \dots$, the estimate is $Q_0 = x_0$ and $Q_k = (1 - w_k)
Q_{k-1} + w_k x_k$. The start has a weight $r$: the step $w_k$ has the mean $1/(r + k)$ and the mean
square $2/((r + k)(r + k + 1))$, for $r + k > 1$ the first two moments of the Beta law with
parameters $1$ and $r + k - 1$. For $r = 0$ the first step is $1$ almost surely and the start is
forgotten.

## Results

* `integral_estimate`: for every real $r$ with $r + k \ne 0$ for $1 \le k \le n$ and $r + n \ne 0$,
  for example $r \ge 0$ and $r + n > 0$, and for integrable steps of mean $1/(r + k)$, the mean of
  $Q_n$ is $m_n = (r x_0 + x_1 + \dots + x_n)/(r + n)$, as with the steps $1/(r + k)$.
* `variance_estimate`: under the same conditions on $r$, if moreover the steps are square integrable
  with mean square $2/((r + k)(r + k + 1))$, the variance of $Q_n$ is $v_n/(r + n + 1)$, where
  $v_n = (r (x_0 - m_n)^2 + \sum_{i=1}^n (x_i - m_n)^2)/(r + n)$ is the variance of the start and
  the observations around $m_n$, with the weight $r$ on the start.
* `dirichlet_average_moments`: under the Dirichlet law with positive parameters
  $\alpha_0, \dots, \alpha_d$ of sum $A$, the average $\sum_i \theta_i x_i$ has the mean
  $m = \sum_i \alpha_i x_i/A$ and the variance $\sum_i \alpha_i (x_i - m)^2/(A(A + 1))$.
* `moments_estimate_eq_dirichlet`: for $r > 0$ the estimate has the mean and the variance of the
  average of $x_0, \dots, x_n$ under the Dirichlet weights of parameters $r, 1, \dots, 1$; for
  $r = 0$ and $n \ge 1$, those of the average of $x_1, \dots, x_n$ under the Dirichlet weights of
  parameters $1, \dots, 1$.
* `integral_variance_estimate`: for $r = 0$, $n \ge 1$ and random observations, uncorrelated, with a
  common mean and the variance $\sigma^2$, the variance of $Q_n$ over the steps is
  $\sigma^2 (n - 1)/(n (n + 1))$ on average over the observations: the same order as the variance
  $\sigma^2/n$ of the mean of the observations for $n \ge 2$, and $0$ for $n = 1$.
* `step_laws`: for $a > 1$ the Beta law with parameters $1$ and $a - 1$, and for $a \ge 1$ a law on
  the two points $0$ and $2/(a + 1)$ of $[0, 1]$, have the mean $1/a$ and the mean square
  $2/(a(a + 1))$.

Only the independence of the steps and their first two moments are used, not their law, and the
steps need only be measurable and square integrable up to the step $n$. This is the model of a table
of action values, one number per action, updated with random steps and without a bonus. Nothing is
claimed on regret, nor on the law of the estimate beyond its first two moments.

## Implementation notes

The start and the observations form one sequence `x`, with `x 0` the start, and the steps are a
sequence `w` whose term `w 0` is not used. With $P_k = r x_0 + \sum_{1 \le i \le k} x_i$ and
$T_k = r x_0^2 + \sum_{1 \le i \le k} x_i^2$, the proof is an induction on the identities
$(r + k)\, \mathbb{E}\, Q_k = P_k$ and $(r + k)(r + k + 1)\, \mathbb{E}\, Q_k^2 = P_k^2 + T_k$,
which also hold for $r = k = 0$. The step $w_{k+1}$ is independent of $Q_k$ because $Q_k$ is
measurable for the σ-algebra of the earlier steps, which is independent of that of $w_{k+1}$. The
Dirichlet law is `dirichletMeasure`, on vectors indexed by $0, \dots, d$; the moments of the
weighted average come from the library's means and second moments of the weights.

## References

* D. Tiapkin and others, *Model-free Posterior Sampling via Learning Rate Randomization*, 2023 (not
  read; unverified)
* D. B. Rubin, *The Bayesian bootstrap*, Annals of Statistics 9, 1981 (not read; unverified)
* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd
  ed., Wiley (1995), ch. 25, §2 (moments of the beta distribution) (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.RandomAveragingSteps

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Definitions -/

/-- **Estimate with random averaging steps.** Let $x_0$ be a start, $x_1, x_2, \dots$ real
observations and $w_1, w_2, \dots$ real random variables, the steps. The estimate is $Q_0 = x_0$ and
$Q_k = (1 - w_k) Q_{k-1} + w_k x_k$ for $k \ge 1$.

Source: introduced here as notation. -/
def estimate (x : ℕ → ℝ) (w : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => x 0
  | k + 1 => fun ω => (1 - w (k + 1) ω) * estimate x w k ω + w (k + 1) ω * x (k + 1)

/-- **Mean of the start and the observations, with a weight on the start.** Let $x_0$ be a start and
$x_1, x_2, \dots$ real observations, and let $r$ be a real number, the weight of the start. For a
natural number $n$, $m_n = (r x_0 + x_1 + \dots + x_n)/(r + n)$, read as $0$ when $r + n = 0$.

Source: introduced here as notation. -/
noncomputable def weightedMean (r : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (r * x 0 + ∑ i ∈ Icc 1 n, x i) / (r + n)

/-- **Variance of the start and the observations, with a weight on the start.** Let $x_0$ be a start
and $x_1, x_2, \dots$ real observations, and let $r$ be a real number, the weight of the start. For
a natural number $n$ and $m_n = (r x_0 + x_1 + \dots + x_n)/(r + n)$, $v_n = \bigl(r (x_0 - m_n)^2 +
\sum_{i=1}^n (x_i - m_n)^2\bigr)/(r + n)$, a fraction with denominator $0$ being read as $0$.

Source: introduced here as notation. -/
noncomputable def weightedVar (r : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (r * (x 0 - weightedMean r x n) ^ 2 + ∑ i ∈ Icc 1 n, (x i - weightedMean r x n) ^ 2) / (r + n)

/-! ### Independence of a step from the past -/

-- The estimate depends only on the steps that it has used.
private lemma estimate_congr (x : ℕ → ℝ) {w w' : ℕ → Ω → ℝ} {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → w j = w' j) : estimate x w k = estimate x w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := h (k + 1) le_add_self le_rfl
    have ih' := ih fun j hj hjk => h j hj (hjk.trans k.le_succ)
    funext ω
    simp only [estimate, hk, ih']

-- The σ-algebra of the steps up to `k`.
@[instance_reducible]
private def past (w : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iio (k + 1), MeasurableSpace.comap (w j) inferInstance

private lemma measurable_step_past (w : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable[past w (k + 1)] (w (k + 1)) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio (k + 1 + 1)) =>
    MeasurableSpace.comap (w j) inferInstance) (k + 1) (Set.mem_Iio.2 (k + 1).lt_succ_self))

private lemma past_mono (w : ℕ → Ω → ℝ) (k : ℕ) : past w k ≤ past w (k + 1) :=
  iSup₂_mono' fun j hj =>
    ⟨j, Set.mem_Iio.2 ((Set.mem_Iio.1 hj).trans (k + 1).lt_succ_self), le_rfl⟩

private lemma measurable_estimate_past (x : ℕ → ℝ) (w : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable[past w k] (estimate x w k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hw := measurable_step_past w k
    have hq := ih.mono (past_mono w k) le_rfl
    exact ((measurable_const.sub hw).mul hq).add (hw.mul measurable_const)

-- For a sequence of measurable steps, the step `k + 1` is independent of the estimate after `k`
-- steps.
private lemma indepFun_step_estimate_of_measurable (x : ℕ → ℝ) {w : ℕ → Ω → ℝ}
    (hwm : ∀ j, Measurable (w j)) (hind : iIndepFun w μ) (k : ℕ) :
    IndepFun (w (k + 1)) (estimate x w k) μ := by
  rw [iIndepFun_iff_iIndep] at hind
  have h := indep_iSup_of_disjoint (fun j => (hwm j).comap_le) hind
    (S := {k + 1}) (T := Set.Iio (k + 1)) (by simp)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · exact le_iSup₂ (f := fun j (_ : j ∈ ({k + 1} : Set ℕ)) =>
      MeasurableSpace.comap (w j) inferInstance) (k + 1) rfl
  · exact (measurable_estimate_past x w k).comap_le

-- The step `k + 1` is independent of the estimate after `k` steps when the steps used are
-- measurable: the other steps are replaced by `0`.
private lemma indepFun_step_estimate (x : ℕ → ℝ) {w : ℕ → Ω → ℝ} (hind : iIndepFun w μ) {k : ℕ}
    (hwm : ∀ j, 1 ≤ j → j ≤ k + 1 → Measurable (w j)) :
    IndepFun (w (k + 1)) (estimate x w k) μ := by
  classical
  set g : ℕ → ℝ → ℝ := fun j y => if 1 ≤ j ∧ j ≤ k + 1 then y else 0 with hg
  set w' : ℕ → Ω → ℝ := fun j => g j ∘ w j with hw'
  have hgm : ∀ j, Measurable (g j) := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ k + 1
    · have : g j = id := by funext y; simp [hg, h]
      rw [this]; exact measurable_id
    · have : g j = fun _ => 0 := by funext y; simp [hg, h]
      rw [this]; exact measurable_const
  have hind' : iIndepFun w' μ := hind.comp g hgm
  have hwm' : ∀ j, Measurable (w' j) := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ k + 1
    · have : w' j = w j := by funext ω; simp [hw', hg, h]
      rw [this]; exact hwm j h.1 h.2
    · have : w' j = fun _ => 0 := by funext ω; simp [hw', hg, h]
      rw [this]; exact measurable_const
  have heq : ∀ j, 1 ≤ j → j ≤ k + 1 → w j = w' j := fun j h1 h2 => by
    funext ω; simp [hw', hg, h1, h2]
  have h := indepFun_step_estimate_of_measurable x hwm' hind' k
  rwa [← heq (k + 1) le_add_self le_rfl,
    ← estimate_congr x fun j h1 h2 => heq j h1 (h2.trans k.le_succ)] at h

/-! ### The first two moments by induction -/

-- The product of two independent square-integrable variables is square integrable.
private lemma memLp_mul_of_indepFun {f g : Ω → ℝ} (hfg : IndepFun f g μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : MemLp (fun ω => f ω * g ω) 2 μ := by
  have hsq : IndepFun (fun ω => f ω ^ 2) (fun ω => g ω ^ 2) μ :=
    hfg.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint := hsq.integrable_mul hf.integrable_sq hg.integrable_sq
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).2 ?_
  refine hint.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]
  ring

variable {r : ℝ} {w : ℕ → Ω → ℝ} {n : ℕ}

-- The integrability and the mean identity after `k ≤ n` steps.
private lemma mean_moment [IsProbabilityMeasure μ] (hr : ∀ k ∈ Icc 1 n, r + k ≠ 0)
    (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, Integrable (w k) μ)
    (h1 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (r + k)) (x : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    Integrable (estimate x w k) μ ∧
    (r + k) * ∫ ω, estimate x w k ω ∂μ = r * x 0 + ∑ i ∈ Icc 1 k, x i := by
  induction k with
  | zero => exact ⟨integrable_const _, by simp [estimate]⟩
  | succ k ih =>
    obtain ⟨hq, hI1⟩ := ih (k.le_succ.trans hk)
    have hmem : k + 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_add_self, hk⟩
    set q := estimate x w k with hqdef
    set c : ℝ := r + k with hc
    have hc1 : c + 1 ≠ 0 := by
      have := hr (k + 1) hmem; push_cast at this; rw [hc, add_assoc]; exact this
    have hind1 := indepFun_step_estimate x hind (k := k) fun j h1 h2 =>
      hwm j (mem_Icc.2 ⟨h1, h2.trans hk⟩)
    rw [← hqdef] at hind1
    have hv1 := hw (k + 1) hmem
    have hE1 : ∫ ω, w (k + 1) ω ∂μ = 1 / (c + 1) := by
      rw [h1 (k + 1) hmem, hc]; push_cast; ring_nf
    have i1 : IndepFun (fun ω => 1 - w (k + 1) ω) q μ :=
      hind1.comp (measurable_const.sub measurable_id) measurable_id
    have hmw : Integrable (fun ω => 1 - w (k + 1) ω) μ := (integrable_const 1).sub hv1
    have hA : Integrable (fun ω => (1 - w (k + 1) ω) * q ω) μ := i1.integrable_mul hmw hq
    have hB : Integrable (fun ω => w (k + 1) ω * x (k + 1)) μ := hv1.mul_const _
    have hnext : estimate x w (k + 1) =
        fun ω => (1 - w (k + 1) ω) * q ω + w (k + 1) ω * x (k + 1) := rfl
    refine ⟨by rw [hnext]; exact hA.add hB, ?_⟩
    have hm1 : ∫ ω, (1 - w (k + 1) ω) ∂μ = 1 - 1 / (c + 1) := by
      rw [integral_sub (integrable_const _) hv1, hE1]; simp
    rw [hnext, integral_add hA hB, i1.integral_fun_mul_eq_mul_integral hmw.aestronglyMeasurable
      hq.aestronglyMeasurable, hm1, integral_mul_const, hE1,
      sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    rw [show r + (k + 1 : ℝ) = c + 1 by rw [hc]; ring, ← add_assoc, ← hI1]
    field_simp
    ring

-- A square-integrable variable of mean `1 / c` and mean square `2 / (c (c + 1))` has
-- `c + 1 ≠ 0`, since its variance is nonnegative.
private lemma add_one_ne_zero_of_moments [IsProbabilityMeasure μ] {v : Ω → ℝ} (hv : MemLp v 2 μ)
    {c : ℝ} (h1 : ∫ ω, v ω ∂μ = 1 / c) (h2 : ∫ ω, v ω ^ 2 ∂μ = 2 / (c * (c + 1))) :
    c + 1 ≠ 0 := by
  intro h
  have hvar := variance_nonneg v μ
  rw [variance_eq_sub hv] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [h2, h1, h, mul_zero, div_zero, show c = -1 by linarith] at hvar
  norm_num at hvar

-- The square integrability and the second-moment identity after `k ≤ n` steps.
private lemma second_moment [IsProbabilityMeasure μ] (hr : ∀ k ∈ Icc 1 n, r + k ≠ 0)
    (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, MemLp (w k) 2 μ)
    (h1 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (r + k))
    (h2 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / ((r + k) * (r + k + 1)))
    (x : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    MemLp (estimate x w k) 2 μ ∧
    (r + k) * (r + k + 1) * ∫ ω, estimate x w k ω ^ 2 ∂μ =
      (r * x 0 + ∑ i ∈ Icc 1 k, x i) ^ 2 + (r * x 0 ^ 2 + ∑ i ∈ Icc 1 k, x i ^ 2) := by
  have hw1 : ∀ k ∈ Icc 1 n, Integrable (w k) μ := fun k hk => (hw k hk).integrable one_le_two
  induction k with
  | zero =>
    refine ⟨memLp_const _, ?_⟩
    simp [estimate]
    ring
  | succ k ih =>
    obtain ⟨hq, hI2⟩ := ih (k.le_succ.trans hk)
    have hI1 := (mean_moment hr hind hwm hw1 h1 x (k.le_succ.trans hk)).2
    have hmem : k + 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_add_self, hk⟩
    set q := estimate x w k with hqdef
    set c : ℝ := r + k with hc
    have hc1 : c + 1 ≠ 0 := by
      have := hr (k + 1) hmem; push_cast at this; rw [hc, add_assoc]; exact this
    have hc2 : c + 2 ≠ 0 := by
      have := add_one_ne_zero_of_moments (hw (k + 1) hmem) (h1 (k + 1) hmem) (h2 (k + 1) hmem)
      push_cast at this; rw [hc]; intro h; exact this (by linear_combination h)
    have hind1 := indepFun_step_estimate x hind (k := k) fun j h1 h2 =>
      hwm j (mem_Icc.2 ⟨h1, h2.trans hk⟩)
    rw [← hqdef] at hind1
    have hv := hw (k + 1) hmem
    have hv1 : Integrable (w (k + 1)) μ := hv.integrable one_le_two
    have hv2 : Integrable (fun ω => w (k + 1) ω ^ 2) μ := hv.integrable_sq
    have hq1 : Integrable q μ := hq.integrable one_le_two
    have hq2 : Integrable (fun ω => q ω ^ 2) μ := hq.integrable_sq
    have hE1 : ∫ ω, w (k + 1) ω ∂μ = 1 / (c + 1) := by
      rw [h1 (k + 1) hmem, hc]; push_cast; ring_nf
    have hE2 : ∫ ω, w (k + 1) ω ^ 2 ∂μ = 2 / ((c + 1) * (c + 2)) := by
      rw [h2 (k + 1) hmem, hc]; push_cast; ring_nf
    -- the moments of `(1 - w_{k+1})²` and `(1 - w_{k+1}) w_{k+1}`
    have hm2 : ∫ ω, (1 - w (k + 1) ω) ^ 2 ∂μ =
        1 - 2 * (1 / (c + 1)) + 2 / ((c + 1) * (c + 2)) := by
      have e : (fun ω => (1 - w (k + 1) ω) ^ 2) =
          fun ω => 1 - 2 * w (k + 1) ω + w (k + 1) ω ^ 2 := by
        funext ω; ring
      have i12 : Integrable (fun ω => 1 - 2 * w (k + 1) ω) μ :=
        (integrable_const _).sub (hv1.const_mul 2)
      rw [e, integral_add (f := fun ω => 1 - 2 * w (k + 1) ω) (g := fun ω => w (k + 1) ω ^ 2)
        i12 hv2, integral_sub (integrable_const _) (hv1.const_mul 2), integral_const_mul, hE1,
        hE2]
      simp
    have hm3 : ∫ ω, (1 - w (k + 1) ω) * w (k + 1) ω ∂μ =
        1 / (c + 1) - 2 / ((c + 1) * (c + 2)) := by
      have e : (fun ω => (1 - w (k + 1) ω) * w (k + 1) ω) =
          fun ω => w (k + 1) ω - w (k + 1) ω ^ 2 := by
        funext ω; ring
      rw [e, integral_sub hv1 hv2, hE1, hE2]
    -- independence of functions of `w_{k+1}` and of `q`
    have i1 : IndepFun (fun ω => 1 - w (k + 1) ω) q μ :=
      hind1.comp (measurable_const.sub measurable_id) measurable_id
    have i2 : IndepFun (fun ω => (1 - w (k + 1) ω) ^ 2) (fun ω => q ω ^ 2) μ :=
      hind1.comp ((measurable_const.sub measurable_id).pow_const 2) (measurable_id.pow_const 2)
    have i3 : IndepFun (fun ω => (1 - w (k + 1) ω) * w (k + 1) ω) q μ :=
      hind1.comp ((measurable_const.sub measurable_id).mul measurable_id) measurable_id
    have hmw : MemLp (fun ω => 1 - w (k + 1) ω) 2 μ := (memLp_const 1).sub hv
    have hA : MemLp (fun ω => (1 - w (k + 1) ω) * q ω) 2 μ := memLp_mul_of_indepFun i1 hmw hq
    have hB : MemLp (fun ω => w (k + 1) ω * x (k + 1)) 2 μ := hv.mul_const _
    have hnext : estimate x w (k + 1) =
        fun ω => (1 - w (k + 1) ω) * q ω + w (k + 1) ω * x (k + 1) := rfl
    refine ⟨by rw [hnext]; exact hA.add hB, ?_⟩
    have e : (fun ω => ((1 - w (k + 1) ω) * q ω + w (k + 1) ω * x (k + 1)) ^ 2) = fun ω =>
        (1 - w (k + 1) ω) ^ 2 * q ω ^ 2 +
          2 * x (k + 1) * ((1 - w (k + 1) ω) * w (k + 1) ω * q ω) +
          x (k + 1) ^ 2 * w (k + 1) ω ^ 2 := by
      funext ω; ring
    have j1 : Integrable (fun ω => (1 - w (k + 1) ω) ^ 2 * q ω ^ 2) μ :=
      i2.integrable_mul hmw.integrable_sq hq2
    have hmw' : Integrable (fun ω => (1 - w (k + 1) ω) * w (k + 1) ω) μ := by
      have e' : (fun ω => (1 - w (k + 1) ω) * w (k + 1) ω) =
          fun ω => w (k + 1) ω - w (k + 1) ω ^ 2 := by
        funext ω; ring
      rw [e']; exact hv1.sub hv2
    have j2 : Integrable (fun ω => (1 - w (k + 1) ω) * w (k + 1) ω * q ω) μ :=
      i3.integrable_mul hmw' hq1
    have hint2 : ∫ ω, (1 - w (k + 1) ω) ^ 2 * q ω ^ 2 ∂μ =
        (∫ ω, (1 - w (k + 1) ω) ^ 2 ∂μ) * ∫ ω, q ω ^ 2 ∂μ :=
      i2.integral_fun_mul_eq_mul_integral (hmw.aestronglyMeasurable.pow 2)
        (hq.aestronglyMeasurable.pow 2)
    have hint3 : ∫ ω, (1 - w (k + 1) ω) * w (k + 1) ω * q ω ∂μ =
        (∫ ω, (1 - w (k + 1) ω) * w (k + 1) ω ∂μ) * ∫ ω, q ω ∂μ :=
      i3.integral_fun_mul_eq_mul_integral
        (hmw.aestronglyMeasurable.mul hv.aestronglyMeasurable) hq.aestronglyMeasurable
    have j12 : Integrable (fun ω => (1 - w (k + 1) ω) ^ 2 * q ω ^ 2 +
        2 * x (k + 1) * ((1 - w (k + 1) ω) * w (k + 1) ω * q ω)) μ := j1.add (j2.const_mul _)
    have j3 : Integrable (fun ω => x (k + 1) ^ 2 * w (k + 1) ω ^ 2) μ := hv2.const_mul _
    have j2' : Integrable (fun ω => 2 * x (k + 1) * ((1 - w (k + 1) ω) * w (k + 1) ω * q ω)) μ :=
      j2.const_mul _
    rw [hnext, e, integral_add j12 j3, integral_add j1 j2', integral_const_mul,
      integral_const_mul, hint2, hint3, hm2, hm3, hE2, sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    rw [show r + (k + 1 : ℝ) = c + 1 by rw [hc]; ring]
    have eA : (c + 1) * (c + 1 + 1) * (1 - 2 * (1 / (c + 1)) + 2 / ((c + 1) * (c + 2))) =
        c * (c + 1) := by field_simp; ring
    have eB : (c + 1) * (c + 1 + 1) * (1 / (c + 1) - 2 / ((c + 1) * (c + 2))) = c := by
      field_simp; ring
    have eC : (c + 1) * (c + 1 + 1) * (2 / ((c + 1) * (c + 2))) = 2 := by
      field_simp; ring
    have expand : ∀ A B C S E : ℝ, (c + 1) * (c + 1 + 1) * (A * S + 2 * x (k + 1) * (B * E) +
        x (k + 1) ^ 2 * C) = ((c + 1) * (c + 1 + 1) * A) * S +
          2 * x (k + 1) * (((c + 1) * (c + 1 + 1) * B) * E) +
            x (k + 1) ^ 2 * ((c + 1) * (c + 1 + 1) * C) :=
      fun A B C S E => by ring
    rw [expand, eA, eB, eC]
    linear_combination hI2 + 2 * x (k + 1) * hI1

-- The sum of squared deviations from a point.
private lemma sum_sq_sub (x : ℕ → ℝ) (n : ℕ) (m : ℝ) :
    ∑ i ∈ Icc 1 n, (x i - m) ^ 2 =
      ∑ i ∈ Icc 1 n, x i ^ 2 - 2 * m * ∑ i ∈ Icc 1 n, x i + n * m ^ 2 := by
  have h : ∀ i, (x i - m) ^ 2 = x i ^ 2 - 2 * m * x i + m ^ 2 := fun i => by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  push_cast
  ring

-- The weighted variance in terms of the two sums.
private lemma weightedVar_eq (x : ℕ → ℝ) (hn : r + n ≠ 0) :
    weightedVar r x n = ((r + n) * (r * x 0 ^ 2 + ∑ i ∈ Icc 1 n, x i ^ 2) -
      (r * x 0 + ∑ i ∈ Icc 1 n, x i) ^ 2) / (r + n) ^ 2 := by
  unfold weightedVar
  rw [sum_sq_sub]
  unfold weightedMean
  field_simp
  ring

/-! ### The theorems -/

/-- **With independent integrable random steps of mean $1/(r + k)$ at step $k$, the mean of the
estimate after $n$ steps is $(r x_0 + x_1 + \dots + x_n)/(r + n)$, for every real number $r$ with
$r + k \ne 0$ for $1 \le k \le n$ and $r + n \ne 0$.** Let $x_0$ be a start and $x_1, x_2, \dots$
real observations, and let $w_1, w_2, \dots$ be independent random steps on a probability space,
with $w_1, \dots, w_n$ measurable. The estimate is $Q_0 = x_0$ and $Q_k = (1 - w_k) Q_{k-1} + w_k
x_k$. Let $r$ be a real number, the weight of the start, with $r + k \ne 0$ for $1 \le k \le n$ and
$r + n \ne 0$, for example $r \ge 0$ and $r + n > 0$, and let $m_n = (r x_0 + x_1 + \dots +
x_n)/(r + n)$. Assume that $w_k$ is integrable with mean $1/(r + k)$ for $1 \le k \le n$. Then the
mean of $Q_n$ is $m_n$.

For $r = 0$ the first step has mean $1$, and the start does not count in the mean.

Source: derived here. Randomized learning rates that make value estimates behave like samples of a
posterior are the subject of D. Tiapkin and others, *Model-free Posterior Sampling via Learning Rate
Randomization*, 2023 (not read; unverified). -/
theorem integral_estimate [IsProbabilityMeasure μ] (hr : ∀ k ∈ Icc 1 n, r + k ≠ 0)
    (hn : r + n ≠ 0) (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, Integrable (w k) μ)
    (h1 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (r + k)) (x : ℕ → ℝ) :
    ∫ ω, estimate x w n ω ∂μ = weightedMean r x n := by
  have h := (mean_moment hr hind hwm hw h1 x le_rfl).2
  unfold weightedMean
  rw [← h]
  field_simp

/-- **With independent square-integrable random steps of mean $1/(r + k)$ and mean square $2/((r +
k)(r + k + 1))$ at step $k$, the variance of the estimate after $n$ steps is the weighted variance
of the start and the observations divided by $r + n + 1$, for every real number $r$ with $r + k \ne
0$ for $1 \le k \le n$ and $r + n \ne 0$.** Let $x_0$ be a start and $x_1, x_2, \dots$ real
observations, and let $w_1, w_2, \dots$ be independent random steps on a probability space, with
$w_1, \dots, w_n$ measurable. The estimate is $Q_0 = x_0$ and $Q_k = (1 - w_k) Q_{k-1} + w_k x_k$.
Let $r$ be a real number, the weight of the start, with $r + k \ne 0$ for $1 \le k \le n$ and $r + n
\ne 0$, for example $r \ge 0$ and $r + n > 0$, and let $m_n = (r x_0 + x_1 + \dots + x_n)/(r + n)$.
Assume that for $1 \le k \le n$ the step $w_k$ is square integrable, with mean $1/(r + k)$ and mean
square $2/((r + k)(r + k + 1))$. Let $v_n = (r (x_0 - m_n)^2 + \sum_{i=1}^n (x_i - m_n)^2)/(r + n)$.
Then:

1. $Q_n$ is square integrable;
2. the variance of $Q_n$ is $v_n/(r + n + 1)$.

Source: derived here. Randomized learning rates that make value estimates behave like samples of a
posterior are the subject of D. Tiapkin and others, *Model-free Posterior Sampling via Learning Rate
Randomization*, 2023 (not read; unverified). -/
theorem variance_estimate [IsProbabilityMeasure μ] (hr : ∀ k ∈ Icc 1 n, r + k ≠ 0)
    (hn : r + n ≠ 0) (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, MemLp (w k) 2 μ)
    (h1 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (r + k))
    (h2 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / ((r + k) * (r + k + 1)))
    (x : ℕ → ℝ) :
    MemLp (estimate x w n) 2 μ ∧
    Var[estimate x w n; μ] = weightedVar r x n / (r + n + 1) := by
  have hw1 : ∀ k ∈ Icc 1 n, Integrable (w k) μ := fun k hk => (hw k hk).integrable one_le_two
  obtain ⟨hmem, hS⟩ := second_moment hr hind hwm hw h1 h2 x le_rfl
  have hM := integral_estimate hr hn hind hwm hw1 h1 x
  refine ⟨hmem, ?_⟩
  -- with no step, the estimate is the start and both sides vanish
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have hr0 : r ≠ 0 := by simpa using hn
    have hc : estimate x w 0 = fun _ => x 0 := rfl
    rw [hc, variance_eq_sub (memLp_const _)]
    simp [weightedVar, weightedMean, hr0]
  rw [variance_eq_sub hmem, weightedVar_eq x hn]
  simp only [Pi.pow_apply]
  rw [hM]
  unfold weightedMean
  have hA := hn
  have hA1 : r + n + 1 ≠ 0 := by
    have hmem : n ∈ Icc 1 n := mem_Icc.2 ⟨hpos, le_rfl⟩
    exact add_one_ne_zero_of_moments (hw n hmem) (h1 n hmem) (h2 n hmem)
  have hS' : ∫ ω, estimate x w n ω ^ 2 ∂μ = ((r * x 0 + ∑ i ∈ Icc 1 n, x i) ^ 2 +
      (r * x 0 ^ 2 + ∑ i ∈ Icc 1 n, x i ^ 2)) / ((r + n) * (r + n + 1)) := by
    rw [← hS]; field_simp
  rw [hS']
  field_simp
  ring

/-- **With independent square-integrable random steps of mean $1/k$ and mean square $2/(k(k + 1))$
and uncorrelated square-integrable observations of variance $\sigma^2$ with a common mean, the
variance of the estimate after $n \ge 1$ steps is $\sigma^2(n - 1)/(n(n + 1))$ on average over the
observations.** Let $w_1, w_2, \dots$ be independent random steps on a probability space, with $w_1,
\dots, w_n$ measurable and square integrable, $w_k$ of mean $1/k$ and mean square $2/(k(k + 1))$ for
$1 \le k \le n$, where $n \ge 1$. On a second probability space, let $X_1, \dots, X_n$ be
square-integrable random variables with the same mean, the variance $\sigma^2$, and covariance $0$
for different indices; $X_0$ is arbitrary. For each outcome of the observations, let $V$ be the
variance, over the steps, of the estimate $Q_n$ with the start $X_0$ and the observations $X_1,
\dots, X_n$. Then the mean of $V$ is $\sigma^2 (n - 1)/(n (n + 1))$.

Source: derived here. Randomized learning rates that make value estimates behave like samples of a
posterior are the subject of D. Tiapkin and others, *Model-free Posterior Sampling via Learning Rate
Randomization*, 2023 (not read; unverified). -/
theorem integral_variance_estimate [IsProbabilityMeasure μ] (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, MemLp (w k) 2 μ)
    (h1 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / k)
    (h2 : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / (k * (k + 1)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω' → ℝ} {a σ : ℝ} (hn : 0 < n) (hX : ∀ i ∈ Icc 1 n, MemLp (X i) 2 ν)
    (hmean : ∀ i ∈ Icc 1 n, ∫ ω', X i ω' ∂ν = a)
    (hcov : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, cov[X i, X j; ν] = if i = j then σ ^ 2 else 0) :
    ∫ ω', Var[estimate (fun i => X i ω') w n; μ] ∂ν = σ ^ 2 * (n - 1) / (n * (n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) + n ≠ 0 := by rw [zero_add]; exact hn'.ne'
  have hr0 : ∀ k ∈ Icc 1 n, (0 : ℝ) + k ≠ 0 := fun k hk => by
    rw [zero_add]; exact_mod_cast (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1)
  have h1' : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (0 + k) := fun k hk => by
    rw [zero_add]; exact h1 k hk
  have h2' : ∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / ((0 + k) * (0 + k + 1)) := fun k hk => by
    rw [zero_add]; exact h2 k hk
  -- the variance for each sequence of observations
  have hpt : ∀ ω', Var[estimate (fun i => X i ω') w n; μ] =
      (∑ i ∈ Icc 1 n, X i ω' ^ 2 - (∑ i ∈ Icc 1 n, X i ω') ^ 2 / n) / (n * (n + 1)) := by
    intro ω'
    rw [(variance_estimate hr0 hpos hind hwm hw h1' h2' (fun i => X i ω')).2,
      weightedVar_eq _ hpos]
    simp only [zero_mul, zero_add]
    field_simp
  simp_rw [hpt]
  -- the moments of the observations
  have hprod : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      ∫ ω', X i ω' * X j ω' ∂ν = a ^ 2 + if i = j then σ ^ 2 else 0 := by
    intro i hi j hj
    have h := covariance_eq_sub (hX i hi) (hX j hj)
    rw [hcov i hi j hj, hmean i hi, hmean j hj] at h
    simp only [Pi.mul_apply] at h
    linarith
  have hint : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, Integrable (fun ω' => X i ω' * X j ω') ν :=
    fun i hi j hj => (hX i hi).integrable_mul (hX j hj)
  have hsq : ∫ ω', ∑ i ∈ Icc 1 n, X i ω' ^ 2 ∂ν = n * (a ^ 2 + σ ^ 2) := by
    have hi2 : ∀ i ∈ Icc 1 n, ∫ ω', X i ω' ^ 2 ∂ν = a ^ 2 + σ ^ 2 := fun i hi => by
      rw [show (fun ω' => X i ω' ^ 2) = fun ω' => X i ω' * X i ω' by funext ω'; ring,
        hprod i hi i hi]
      simp
    rw [integral_finsetSum _ fun i hi => (hX i hi).integrable_sq, sum_congr rfl hi2, sum_const,
      Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring
  have hsum2 : ∫ ω', (∑ i ∈ Icc 1 n, X i ω') ^ 2 ∂ν = n ^ 2 * a ^ 2 + n * σ ^ 2 := by
    have e : (fun ω' => (∑ i ∈ Icc 1 n, X i ω') ^ 2) =
        fun ω' => ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, X i ω' * X j ω' := by
      funext ω'; rw [sq, sum_mul_sum]
    rw [e, integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj]
    rw [sum_congr rfl fun i hi => by
      rw [integral_finsetSum _ fun j hj => hint i hi j hj,
        sum_congr rfl fun j hj => hprod i hi j hj]]
    simp only [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, sum_ite_eq, mem_Icc]
    have hite : ∀ i ∈ Icc 1 n, (if 1 ≤ i ∧ i ≤ n then σ ^ 2 else (0 : ℝ)) = σ ^ 2 :=
      fun i hi => by simp [mem_Icc.1 hi]
    rw [sum_congr rfl hite]
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    ring
  have i1 : Integrable (fun ω' => ∑ i ∈ Icc 1 n, X i ω' ^ 2) ν :=
    integrable_finsetSum _ fun i hi => (hX i hi).integrable_sq
  have i2 : Integrable (fun ω' => (∑ i ∈ Icc 1 n, X i ω') ^ 2) ν :=
    (memLp_finsetSum _ fun i hi => hX i hi).integrable_sq
  rw [integral_div, integral_sub i1 (i2.div_const _), integral_div, hsq, hsum2]
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  field_simp
  ring

/-- **The Beta law with parameters $1$ and $a - 1$, for $a > 1$, and a law on two points of
$[0, 1]$, for $a \ge 1$, have the mean $1/a$ and the mean square $2/(a(a + 1))$.** Let $a$ be a real
number.

1. If $a > 1$, the Beta law with parameters $1$ and $a - 1$ has the mean $1/a$ and the mean square
   $2/(a(a + 1))$.
2. If $a \ge 1$, the law that takes the value $2/(a + 1)$ with probability $(a + 1)/(2a)$ and the
   value $0$ otherwise has the mean $1/a$ and the mean square $2/(a(a + 1))$, and
   $0 < 2/(a + 1) \le 1$.

For $a = 1$ the second law is the point mass at $1$.

Source: derived here, except that the first item is a case of the moments of the Beta law: N. L.
Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed., Wiley
(1995), ch. 25, §2 (moments of the beta distribution) (not read; unverified). -/
theorem step_laws (a : ℝ) :
    (1 < a → ∫ y, y ∂betaMeasure 1 (a - 1) = 1 / a ∧
      ∫ y, y ^ 2 ∂betaMeasure 1 (a - 1) = 2 / (a * (a + 1))) ∧
    (1 ≤ a → ∃ p : unitInterval, (p : ℝ) = (a + 1) / (2 * a) ∧
      ∫ y, y ∂bernoulliMeasure (2 / (a + 1)) 0 p = 1 / a ∧
      ∫ y, y ^ 2 ∂bernoulliMeasure (2 / (a + 1)) 0 p = 2 / (a * (a + 1)) ∧
      0 < 2 / (a + 1) ∧ 2 / (a + 1) ≤ 1) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hb : 0 < a - 1 := by linarith
    rw [integral_id_betaMeasure one_pos hb, integral_sq_betaMeasure one_pos hb]
    constructor <;> ring_nf
  · have ha0 : 0 < a := by linarith
    have hp0 : 0 ≤ (a + 1) / (2 * a) := by positivity
    have hp1 : (a + 1) / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    refine ⟨⟨(a + 1) / (2 * a), hp0, hp1⟩, rfl, ?_, ?_, by positivity, ?_⟩
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      field_simp
      ring
    · rw [div_le_one (by positivity)]; linarith

/-! ### Averages under Dirichlet weights -/

section Dirichlet

variable {m : ℕ} {α : Fin (m + 1) → ℝ}

-- The weights of a Dirichlet vector lie in `[0, 1]` almost surely.
private lemma ae_mem_Icc_dirichlet (α : Fin (m + 1) → ℝ) :
    ∀ᵐ θ ∂dirichletMeasure α, ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := by
  filter_upwards [ae_dirichletMeasure α] with θ hθ i
  refine ⟨(hθ.1 i).le, ?_⟩
  rw [← hθ.2]
  exact single_le_sum (fun j _ => (hθ.1 j).le) (mem_univ i)

-- The mean of a weight.
private lemma integral_weight (hα : ∀ i, 0 < α i) (i : Fin (m + 1)) :
    ∫ θ, θ i ∂dirichletMeasure α = α i / ∑ j, α j := by
  have hA : 0 < ∑ j, α j := sum_pos (fun j _ => hα j) univ_nonempty
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_mem_Icc_dirichlet α).mono fun θ h => (h i).1)
    (measurable_pi_apply i).aestronglyMeasurable, lintegral_dirichletMeasure_apply hα i,
    ENNReal.toReal_ofReal (div_nonneg (hα i).le hA.le)]

-- The mean of a product of two weights.
private lemma integral_mul_weight (hα : ∀ i, 0 < α i) (i j : Fin (m + 1)) :
    ∫ θ, θ i * θ j ∂dirichletMeasure α =
      α i * (α j + if j = i then 1 else 0) / ((∑ l, α l) * (∑ l, α l + 1)) := by
  have hA : 0 < ∑ j, α j := sum_pos (fun j _ => hα j) univ_nonempty
  have hnn : 0 ≤ α i * (α j + if j = i then 1 else 0) / ((∑ l, α l) * (∑ l, α l + 1)) := by
    have : 0 ≤ (if j = i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have := hα i; have := hα j; positivity
  have hae := ae_mem_Icc_dirichlet α
  rw [integral_eq_lintegral_of_nonneg_ae (hae.mono fun θ h => mul_nonneg (h i).1 (h j).1)
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
  rw [lintegral_congr_ae (hae.mono fun θ h => ENNReal.ofReal_mul (h i).1),
    lintegral_mul_dirichletMeasure hα i j, ENNReal.toReal_ofReal hnn]

/-- **Under the Dirichlet law with positive parameters $\alpha_0, \dots, \alpha_d$ of sum $A$, the
average $\sum_i \theta_i x_i$ has the mean $m = \sum_i \alpha_i x_i/A$ and the variance
$\sum_i \alpha_i (x_i - m)^2/(A(A + 1))$.** Let $\alpha_0, \dots, \alpha_d$ be positive real numbers
of sum $A$, let $\theta = (\theta_0, \dots, \theta_d)$ have the Dirichlet law with these parameters,
the law of a random vector of positive weights of sum $1$, and let $x_0, \dots, x_d$ be real
numbers. Then:

1. the average $\sum_i \theta_i x_i$ is square integrable;
2. its mean is $m = \sum_i \alpha_i x_i / A$;
3. its variance is $\sum_i \alpha_i (x_i - m)^2 / (A (A + 1))$.

Source: derived here from the first and second moments of the Dirichlet law. -/
theorem dirichlet_average_moments (hα : ∀ i, 0 < α i) (x : Fin (m + 1) → ℝ) :
    MemLp (fun θ => ∑ i, θ i * x i) 2 (dirichletMeasure α) ∧
    ∫ θ, ∑ i, θ i * x i ∂dirichletMeasure α = (∑ i, α i * x i) / ∑ i, α i ∧
    Var[fun θ => ∑ i, θ i * x i; dirichletMeasure α] =
      (∑ i, α i * (x i - (∑ j, α j * x j) / ∑ j, α j) ^ 2) / ((∑ i, α i) * (∑ i, α i + 1)) := by
  have := isProbabilityMeasure_dirichletMeasure hα
  set A := ∑ i, α i with hAdef
  set Pa := ∑ i, α i * x i with hPa
  set Ta := ∑ i, α i * x i ^ 2 with hTa
  have hA : 0 < A := sum_pos (fun j _ => hα j) univ_nonempty
  have hae := ae_mem_Icc_dirichlet α
  have hmeas : Measurable fun θ : Fin (m + 1) → ℝ => ∑ i, θ i * x i :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const
  have hint : ∀ i, Integrable (fun θ : Fin (m + 1) → ℝ => θ i) (dirichletMeasure α) := fun i =>
    Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable 1
      (hae.mono fun θ h => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h i])
  have hint2 : ∀ i j, Integrable (fun θ : Fin (m + 1) → ℝ => θ i * θ j) (dirichletMeasure α) :=
    fun i j => Integrable.of_bound ((measurable_pi_apply i).mul
      (measurable_pi_apply j)).aestronglyMeasurable 1 (hae.mono fun θ h => by
        rw [Real.norm_eq_abs, abs_mul]
        have hi := h i; have hj := h j
        rw [abs_of_nonneg hi.1, abs_of_nonneg hj.1]
        nlinarith)
  have hmem : MemLp (fun θ => ∑ i, θ i * x i) 2 (dirichletMeasure α) :=
    MemLp.of_bound hmeas.aestronglyMeasurable (∑ i, |x i|) (hae.mono fun θ h => by
      rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (h i).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (h i).2)
  have hmean : ∫ θ, ∑ i, θ i * x i ∂dirichletMeasure α = Pa / A := by
    rw [integral_finsetSum _ fun i _ => (hint i).mul_const _]
    simp_rw [integral_mul_const, integral_weight hα]
    rw [hPa, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hsq : ∫ θ, (∑ i, θ i * x i) ^ 2 ∂dirichletMeasure α = (Pa ^ 2 + Ta) / (A * (A + 1)) := by
    have e : (fun θ : Fin (m + 1) → ℝ => (∑ i, θ i * x i) ^ 2) =
        fun θ => ∑ i, ∑ j, x i * x j * (θ i * θ j) := by
      funext θ; rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hint2 i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => (hint2 _ j).const_mul _, integral_const_mul,
      integral_mul_weight hα]
    have hrow : ∀ i, ∑ j, x i * x j * (α i * (α j + if j = i then 1 else 0) / (A * (A + 1))) =
        (x i * α i * Pa + α i * x i ^ 2) / (A * (A + 1)) := fun i => by
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      congr 1
      have : ∀ j, x i * x j * (α i * (α j + if j = i then 1 else 0)) =
          x i * α i * (α j * x j) + (if j = i then α i * x i ^ 2 else 0) := fun j => by
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, sum_ite_eq' univ i]
      simp [hPa]
    rw [sum_congr rfl fun i _ => hrow i, ← sum_div, sum_add_distrib, ← sum_mul, hPa, hTa]
    congr 1
    rw [sum_congr rfl fun i _ => by rw [mul_comm (x i)]]
    ring
  refine ⟨hmem, hmean, ?_⟩
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [hsq, hmean]
  -- `∑ α_i (x_i - m)² = T - P² / A`
  have hdev : ∑ i, α i * (x i - Pa / A) ^ 2 = Ta - Pa ^ 2 / A := by
    have h : ∀ i, α i * (x i - Pa / A) ^ 2 =
        α i * x i ^ 2 - 2 * (Pa / A) * (α i * x i) + (Pa / A) ^ 2 * α i := fun i => by ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← hTa, ← hPa, ← hAdef]
    field_simp
    ring
  rw [hdev]
  have hA0 : A ≠ 0 := hA.ne'
  have hA1 : A + 1 ≠ 0 := by positivity
  field_simp
  ring

end Dirichlet

-- Reindexing a sum over `Fin (n + 1)` with the weight `r` on the first index.
private lemma sum_start_weight (r : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin (n + 1), (if (i : ℕ) = 0 then r else 1) * f i = r * f 0 + ∑ k ∈ Icc 1 n, f k := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, one_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) n, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by rw [add_comm]

-- Reindexing a sum over `Fin n` shifted by one.
private lemma sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, f (i + 1) = ∑ k ∈ Icc 1 n, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) n, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by rw [add_comm]

/-- **With independent square-integrable random steps of mean $1/(r + k)$ and mean square $2/((r +
k)(r + k + 1))$, the estimate after $n$ steps has, for $r > 0$, the mean and the variance of the
average of $x_0, \dots, x_n$ under the Dirichlet weights of parameters $r, 1, \dots, 1$, and, for
$r = 0$ and $n \ge 1$, those of the average of $x_1, \dots, x_n$ under the Dirichlet weights of
parameters $1, \dots, 1$.** Let $x_0$ be a start and $x_1, x_2, \dots$ real observations, and let
$w_1, w_2, \dots$ be independent random steps on a probability space, with $w_1, \dots, w_n$
measurable and square integrable. The estimate is $Q_0 = x_0$ and $Q_k = (1 - w_k) Q_{k-1} + w_k
x_k$. The Dirichlet law with positive parameters $\alpha_0, \dots, \alpha_d$ is the law of a random
vector of positive weights of sum $1$.

1. If $r > 0$ and, for $1 \le k \le n$, the step $w_k$ has the mean $1/(r + k)$ and the mean square
   $2/((r + k)(r + k + 1))$, then $Q_n$ has the same mean and the same variance as
   $\sum_{i=0}^{n} \theta_i x_i$, where $\theta$ has the Dirichlet law with the parameters
   $r, 1, \dots, 1$.
2. If $n \ge 1$ and, for $1 \le k \le n$, the step $w_k$ has the mean $1/k$ and the mean square
   $2/(k(k + 1))$, then $Q_n$ has the same mean and the same variance as
   $\sum_{i=1}^{n} \theta_i x_i$, where $\theta$ has the Dirichlet law with the parameters
   $1, \dots, 1$.

Source: that learning rates drawn from Beta laws give the start and the observations Dirichlet
weights, so that Q-learning with such rates samples like a posterior, is the subject of D. Tiapkin
and others, *Model-free Posterior Sampling via Learning Rate Randomization*, 2023 (not read;
unverified); for $r = 0$ the average under the Dirichlet weights of parameters $1, \dots, 1$ is the
Bayesian bootstrap of D. B. Rubin, *The Bayesian bootstrap*, Annals of Statistics 9, 1981 (not read;
unverified). Derived here: the equality of the first two moments for steps of which only these two
moments are given, with its proof. -/
theorem moments_estimate_eq_dirichlet [IsProbabilityMeasure μ] (hind : iIndepFun w μ)
    (hwm : ∀ k ∈ Icc 1 n, Measurable (w k)) (hw : ∀ k ∈ Icc 1 n, MemLp (w k) 2 μ)
    (x : ℕ → ℝ) :
    (∀ r : ℝ, 0 < r → (∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / (r + k)) →
      (∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / ((r + k) * (r + k + 1))) →
      ∫ ω, estimate x w n ω ∂μ = ∫ θ, ∑ i : Fin (n + 1), θ i * x i
        ∂dirichletMeasure (fun i : Fin (n + 1) => if (i : ℕ) = 0 then r else 1) ∧
      Var[estimate x w n; μ] = Var[fun θ => ∑ i : Fin (n + 1), θ i * x i;
        dirichletMeasure (fun i : Fin (n + 1) => if (i : ℕ) = 0 then r else 1)]) ∧
    (∀ p : ℕ, n = p + 1 → (∀ k ∈ Icc 1 n, ∫ ω, w k ω ∂μ = 1 / k) →
      (∀ k ∈ Icc 1 n, ∫ ω, w k ω ^ 2 ∂μ = 2 / (k * (k + 1))) →
      ∫ ω, estimate x w n ω ∂μ =
        ∫ θ, ∑ i : Fin (p + 1), θ i * x (i + 1) ∂dirichletMeasure (fun _ : Fin (p + 1) => 1) ∧
      Var[estimate x w n; μ] =
        Var[fun θ => ∑ i : Fin (p + 1), θ i * x (i + 1);
          dirichletMeasure (fun _ : Fin (p + 1) => 1)]) := by
  have hw1 : ∀ k ∈ Icc 1 n, Integrable (w k) μ := fun k hk => (hw k hk).integrable one_le_two
  refine ⟨fun r hr h1 h2 => ?_, fun p hp h1 h2 => ?_⟩
  · have hrk : ∀ k ∈ Icc 1 n, r + k ≠ 0 := fun k _ => by positivity
    have hrn : r + n ≠ 0 := by positivity
    set α : Fin (n + 1) → ℝ := fun i => if (i : ℕ) = 0 then r else 1 with hα
    have hαpos : ∀ i, 0 < α i := fun i => by
      simp only [hα]; split_ifs <;> [exact hr; exact one_pos]
    obtain ⟨-, hDm, hDv⟩ := dirichlet_average_moments hαpos (fun i : Fin (n + 1) => x i)
    have hsum : ∀ f : ℕ → ℝ, ∑ i : Fin (n + 1), α i * f i = r * f 0 + ∑ k ∈ Icc 1 n, f k :=
      fun f => sum_start_weight r f n
    have hA : ∑ i, α i = r + n := by
      have := hsum (fun _ => 1)
      simp only [mul_one, sum_const, Nat.card_Icc, nsmul_eq_mul] at this
      rw [this]; push_cast; ring
    have hP : ∑ i, α i * x i = r * x 0 + ∑ k ∈ Icc 1 n, x k := hsum x
    have hmeanEq : (∑ i, α i * x i) / ∑ i, α i = weightedMean r x n := by
      rw [hP, hA]; rfl
    refine ⟨?_, ?_⟩
    · rw [integral_estimate hrk hrn hind hwm hw1 h1 x, hDm, hmeanEq]
    · rw [(variance_estimate hrk hrn hind hwm hw h1 h2 x).2, hDv, hmeanEq, hA,
        hsum (fun k => (x k - weightedMean r x n) ^ 2), weightedVar]
      have hrn1 : r + n + 1 ≠ 0 := by positivity
      field_simp
  · subst hp
    have hrk : ∀ k ∈ Icc 1 (p + 1), (0 : ℝ) + k ≠ 0 := fun k hk => by
      rw [zero_add]; exact_mod_cast (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hk).1)
    have hrn : (0 : ℝ) + (p + 1 : ℕ) ≠ 0 := by positivity
    have h1' : ∀ k ∈ Icc 1 (p + 1), ∫ ω, w k ω ∂μ = 1 / (0 + k) := fun k hk => by
      rw [zero_add]; exact h1 k hk
    have h2' : ∀ k ∈ Icc 1 (p + 1), ∫ ω, w k ω ^ 2 ∂μ = 2 / ((0 + k) * (0 + k + 1)) :=
      fun k hk => by rw [zero_add]; exact h2 k hk
    obtain ⟨-, hDm, hDv⟩ := dirichlet_average_moments (α := fun _ : Fin (p + 1) => (1 : ℝ))
      (fun _ => one_pos) (fun i : Fin (p + 1) => x (i + 1))
    have hA : ∑ _i : Fin (p + 1), (1 : ℝ) = p + 1 := by simp
    have hP : ∑ i : Fin (p + 1), 1 * x (i + 1) = 0 * x 0 + ∑ k ∈ Icc 1 (p + 1), x k := by
      simp only [one_mul, zero_mul, zero_add]; exact sum_shift x (p + 1)
    have hmeanEq : (∑ i : Fin (p + 1), 1 * x (i + 1)) / ∑ _i : Fin (p + 1), (1 : ℝ) =
        weightedMean 0 x (p + 1) := by
      rw [hP, hA, weightedMean]; push_cast; ring_nf
    refine ⟨?_, ?_⟩
    · rw [integral_estimate hrk hrn hind hwm hw1 h1' x, hDm, hmeanEq]
    · rw [(variance_estimate hrk hrn hind hwm hw h1' h2' x).2, hDv, hmeanEq, hA, weightedVar]
      simp only [one_mul, zero_mul, zero_add]
      rw [sum_shift (fun k => (x k - weightedMean 0 x (p + 1)) ^ 2) (p + 1)]
      push_cast
      field_simp

end MathlibExt.Probability.RandomAveragingSteps
