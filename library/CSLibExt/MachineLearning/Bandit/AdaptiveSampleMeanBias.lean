/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The bias of the sample mean of an adaptively played arm

A bandit strategy, or a team that keeps testing the prompts and models that look good, plays an arm
more often when its first rewards are good, and reports the arm by the mean of its rewards at the
end. This sample mean can be biased: an arm abandoned after bad first rewards keeps a low estimate,
while good first rewards are diluted by further plays.

**Setting.** The rewards `x_0, …, x_{n-1}` of one arm are independent, integrable, with laws `ν_t`
that may differ but have the same mean `μ`. Further information `w` (the rewards of the other arms,
the internal randomness of the strategy) has any law and is independent of the rewards; a fixed `w`
is the case of a Dirac law. The number of plays `N(w, x)` is measurable, `1 ≤ N ≤ n`, and is a
stopping rule: for every `t`, whether `N > t` depends only on `w` and `x_0, …, x_{t-1}`. So `N` is
defined by the first `n` draws only (a finite horizon), and `N ≥ 1` is needed for the sample mean
`M = (x_0 + ⋯ + x_{N-1})/N` (`sampleMean`) to be defined. Expectations are under the joint law
`ρ ⊗ ν_0 ⊗ ⋯ ⊗ ν_{n-1}` of `w` and the rewards.

* `integral_sampleMean_sub`: Wald's identity `E[N M] = μ E N`, hence
  `E M - μ = -Cov(M, N)/E N`: the sample mean is biased downward exactly when it is positively
  correlated with the number of plays. If moreover the rewards are square-integrable,
  `|E M - μ| ≤ sd(M) sd(N)/E N`.
* `integral_sampleMean_sign`: if `N` is nondecreasing in each reward separately, the other rewards
  and `w` fixed (a better reward never leads to fewer plays), then `E M ≤ μ`; if `N` is
  nonincreasing in each reward separately, then `E M ≥ μ`.
* `integral_sampleMean_bernoulli`: rewards equal to `1` with probability `p` and to `0` otherwise,
  and a second play exactly when the first reward is `1`: `E M = p(1 + p)/2`, a bias of
  `-p(1 - p)/2`.

**A bandit strategy is an instance** (not formalized). Run a strategy for `n` rounds on the reward
stacks of this library, in which the `m`-th play of an arm gets the `m`-th entry of its stack, and
assume that it plays the arm at least once. Take for `x` the first `n` entries of the stack of the
arm and put everything else in `w`: the stacks of the other arms, the later entries and the
internal randomness. All of these are independent, and whether the arm is played a `(t + 1)`-th
time depends only on rewards seen before, among which only `x_0, …, x_{t-1}` come from its stack;
so the number of plays is a stopping rule in `x` for every `w`. The statements are about a fixed
arm: choosing at the end the arm of largest sample mean adds an effect in the other direction.

The proof writes `M - μ = ∑_t (x_t - μ) 1{N > t}/N` and integrates over `x_t` first, the other
rewards and `w` fixed. The indicator `1{N > t}` does not depend on `x_t`, so multiplying the
displayed identity by `N` cancels `1/N` and gives Wald's identity on taking expectations; when `N`
is nondecreasing in `x_t`, the weight `1{N > t}/N` is nonincreasing in `x_t`, and
`E[(x_t - μ) φ(x_t)] = E[(x_t - μ)(φ(x_t) - φ(μ))] ≤ 0` for a bounded nonincreasing `φ`.

## References

* A. Wald, *On Cumulative Sums of Random Variables*, Annals of Mathematical Statistics 15, 1944 (not
  read; unverified)
* X. Nie, X. Tian, J. Taylor and J. Zou, *Why Adaptively Collected Data Have Negative Bias and How
  to Correct for It*, AISTATS 2018, Theorem 1 and Section 3 (not read; unverified)
* J. Bowden and L. Trippa, *Unbiased Estimation for Response Adaptive Clinical Trials*, Statistical
  Methods in Medical Research 26(5), 2017, 2376–2388, Section 3, equation (6) (not read; unverified)
* J. Shin, A. Ramdas and A. Rinaldo, *Are sample means in multi-armed bandits positively or
  negatively biased?*, NeurIPS 2019, Theorem 7 and Proposition 5 (not read; unverified)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Cslib.MachineLearning.Bandit.AdaptiveSampleMeanBias

variable {n : ℕ} {W : Type*} [MeasurableSpace W]

/-- **Sample mean over the first plays.** For a set $W$, a natural number $n$, a map $N$ from $W
\times \mathbb R^n$ to the natural numbers and $z = (w, x)$ with $x = (x_0, \dots, x_{n-1})$, the
sum of the $x_t$ with $t < N(z)$ divided by $N(z)$: the mean of the first $N(z)$ rewards when $1 \le
N(z) \le n$, the sum of all of them divided by $N(z)$ when $N(z) > n$, and $0$ when $N(z) = 0$.

Source: introduced here as notation. -/
noncomputable def sampleMean (N : W × (Fin n → ℝ) → ℕ) (z : W × (Fin n → ℝ)) : ℝ :=
  (∑ t : Fin n, if (t : ℕ) < N z then z.2 t else 0) / N z

/-! ### One coordinate -/

-- If `g` is measurable, bounded and nonincreasing in the coordinate `t`, then
-- `∫ (x_t - μ) g(x) ≤ 0` under a product of laws whose coordinate `t` has mean `μ`.
private theorem integral_coord_mul_le (ν : Fin n → Measure ℝ) [∀ t, IsProbabilityMeasure (ν t)]
    {μ : ℝ} (t : Fin n) (hint : Integrable id (ν t)) (hmean : ∫ a, a ∂ν t = μ)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hanti : ∀ x, Antitone fun a ↦ g (Function.update x t a)) :
    ∫ x, (x t - μ) * g x ∂Measure.pi ν ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := t.pos; omega⟩
  have hmp := measurePreserving_piFinSuccAbove (fun i ↦ ν i) t
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) t
  have hcoord : Integrable (fun x : Fin (m + 1) → ℝ ↦ x t - μ) (Measure.pi ν) := by
    have h := (measurePreserving_eval ν t).integrable_comp (g := fun a : ℝ ↦ a - μ)
      (hint.sub (integrable_const μ)).aestronglyMeasurable
    exact h.2 (hint.sub (integrable_const μ))
  have hF : Integrable (fun x : Fin (m + 1) → ℝ ↦ (x t - μ) * g x) (Measure.pi ν) := by
    refine (hcoord.bdd_mul (c := C) hg.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [Real.norm_eq_abs]; exact hC x
  rw [← hmp.symm.integral_comp' (fun x : Fin (m + 1) → ℝ ↦ (x t - μ) * g x)]
  have hF' := (hmp.symm.integrable_comp hF.aestronglyMeasurable).2 hF
  rw [integral_prod_symm]
  swap
  · exact hF'
  refine integral_nonpos fun y ↦ ?_
  have he : ∀ a : ℝ, e.symm (a, y) = Fin.insertNth t a y := fun a ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hat : ∀ a : ℝ, e.symm (a, y) t = a := fun a ↦ by
    rw [he]; exact Fin.insertNth_apply_same _ _ _
  simp only [hat]
  -- The inner integral over the coordinate `t`.
  set φ : ℝ → ℝ := fun a ↦ g (e.symm (a, y))
  have hφ : Antitone φ := by
    intro a b hab
    have := hanti (e.symm (0, y)) hab
    simpa [φ, he, Fin.update_insertNth] using this
  have hφm : Measurable φ := hg.comp (e.symm.measurable.comp
    (measurable_id.prodMk measurable_const))
  have hint0 : Integrable (fun a : ℝ ↦ a - μ) (ν t) := hint.sub (integrable_const μ)
  have hint' : Integrable (fun a : ℝ ↦ (a - μ) * φ a) (ν t) :=
    (hint0.bdd_mul (c := C) hφm.aestronglyMeasurable
      (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs]; exact hC _)).congr
      (ae_of_all _ fun a ↦ mul_comm _ _)
  have hsplit : ∫ a, (a - μ) * φ a ∂ν t =
      ∫ a, (a - μ) * (φ a - φ μ) ∂ν t + (∫ a, (a - μ) ∂ν t) * φ μ := by
    rw [← integral_mul_const, ← integral_add]
    · congr 1; ext a; ring
    · exact (hint'.sub (hint0.mul_const (φ μ))).congr
        (ae_of_all _ fun a ↦ by simp only [Pi.sub_apply]; ring)
    · exact hint0.mul_const _
  have h0 : ∫ a, (a - μ) ∂ν t = 0 := by
    change ∫ a, (id a - μ) ∂ν t = 0
    rw [integral_sub hint (integrable_const μ)]
    simp [hmean]
  change ∫ a, (a - μ) * φ a ∂ν t ≤ 0
  rw [hsplit, h0, zero_mul, add_zero]
  refine integral_nonpos fun a ↦ ?_
  rcases le_total a μ with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hφ h])
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hφ h])

section Product

variable (ρ : Measure W) [IsProbabilityMeasure ρ] (ν : Fin n → Measure ℝ)
  [∀ t, IsProbabilityMeasure (ν t)]

-- Under the product law, the coordinate `t` of the rewards has the law `ν t`.
private theorem measurePreserving_coord (t : Fin n) :
    MeasurePreserving (fun z : W × (Fin n → ℝ) ↦ z.2 t) (ρ.prod (Measure.pi ν)) (ν t) :=
  (measurePreserving_eval ν t).comp measurePreserving_snd

-- The coordinate `t` of the rewards is integrable under the product law.
private theorem integrable_coord {t : Fin n} (hint : Integrable id (ν t)) :
    Integrable (fun z : W × (Fin n → ℝ) ↦ z.2 t) (ρ.prod (Measure.pi ν)) :=
  ((measurePreserving_coord ρ ν t).integrable_comp hint.aestronglyMeasurable).2 hint

variable {ρ ν}

-- The one-coordinate inequality under the product with the other information.
private theorem integral_coord_mul_le' {μ : ℝ} (t : Fin n) (hint : Integrable id (ν t))
    (hmean : ∫ a, a ∂ν t = μ) {h : W × (Fin n → ℝ) → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ z, |h z| ≤ C) (hanti : ∀ w x, Antitone fun a ↦ h (w, Function.update x t a)) :
    ∫ z, (z.2 t - μ) * h z ∂(ρ.prod (Measure.pi ν)) ≤ 0 := by
  have hint' : Integrable (fun z : W × (Fin n → ℝ) ↦ (z.2 t - μ) * h z)
      (ρ.prod (Measure.pi ν)) :=
    (((integrable_coord ρ ν hint).sub (integrable_const μ)).bdd_mul (c := C)
      hh.aestronglyMeasurable (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)).congr
      (ae_of_all _ fun z ↦ mul_comm _ _)
  rw [integral_prod _ hint']
  exact integral_nonpos fun w ↦ integral_coord_mul_le ν t hint hmean
    (hh.comp (measurable_const.prodMk measurable_id)) (fun x ↦ hC _) (hanti w)

end Product

/-! ### The sample mean -/

-- The number of `t < n` with `t < m` is `m`, for `m ≤ n`.
private theorem sum_ite_lt {m : ℕ} (hm : m ≤ n) :
    ∑ t : Fin n, (if (t : ℕ) < m then (1 : ℝ) else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t < m then (1 : ℝ) else 0), ← sum_filter,
    sum_const, nsmul_one]
  congr 1
  rw [show (range n).filter (· < m) = range m by ext t; simp; omega, card_range]

variable {N : W × (Fin n → ℝ) → ℕ}

omit [MeasurableSpace W] in
-- `N M - μ N = ∑_t (x_t - μ) 1{t < N}`.
private theorem mul_sampleMean_sub (μ : ℝ) {z : W × (Fin n → ℝ)} (hN1 : 1 ≤ N z)
    (hNn : N z ≤ n) : (N z : ℝ) * sampleMean N z - μ * N z =
      ∑ t : Fin n, (z.2 t - μ) * (if (t : ℕ) < N z then 1 else 0) := by
  have hN : (N z : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ N z := by exact_mod_cast hN1
                                linarith
  rw [sampleMean, mul_div_cancel₀ _ hN, ← sum_ite_lt (n := n) hNn, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

omit [MeasurableSpace W] in
-- `M - μ = ∑_t (x_t - μ) 1{t < N} / N`.
private theorem sampleMean_sub (μ : ℝ) {z : W × (Fin n → ℝ)} (hN1 : 1 ≤ N z) (hNn : N z ≤ n) :
    sampleMean N z - μ =
      ∑ t : Fin n, (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) / N z else 0) := by
  have hN : (0 : ℝ) < N z := by exact_mod_cast hN1
  have h := mul_sampleMean_sub μ hN1 hNn
  have e : ∑ t : Fin n, (z.2 t - μ) * (if (t : ℕ) < N z then 1 / (N z : ℝ) else 0) =
      (∑ t : Fin n, (z.2 t - μ) * (if (t : ℕ) < N z then 1 else 0)) / N z := by
    rw [sum_div]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · field_simp
    · simp
  rw [e, ← h]
  field_simp

-- The sample mean is measurable when `N` is.
private theorem measurable_sampleMean (hNm : Measurable N) : Measurable (sampleMean N) := by
  have hNr : Measurable fun z ↦ (N z : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp hNm
  refine (Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_ ((measurable_pi_apply t).comp
    measurable_snd) measurable_const).div hNr
  exact measurableSet_lt measurable_const hNm

omit [MeasurableSpace W] in
-- `|M| ≤ ∑_t |x_t|` when `N ≥ 1`.
private theorem abs_sampleMean_le {z : W × (Fin n → ℝ)} (hN1 : 1 ≤ N z) :
    |sampleMean N z| ≤ ∑ t : Fin n, |z.2 t| := by
  have hN : (1 : ℝ) ≤ N z := by exact_mod_cast hN1
  rw [sampleMean, abs_div, abs_of_pos (by linarith : (0 : ℝ) < N z)]
  calc |∑ t : Fin n, if (t : ℕ) < N z then z.2 t else 0| / N z
      ≤ |∑ t : Fin n, if (t : ℕ) < N z then z.2 t else 0| :=
        div_le_self (abs_nonneg _) hN
    _ ≤ ∑ t : Fin n, |if (t : ℕ) < N z then z.2 t else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin n, |z.2 t| := sum_le_sum fun t _ ↦ by split_ifs <;> simp

-- A stopping rule: whether `t < N` does not depend on the coordinate `t` of the rewards.
omit [MeasurableSpace W] in
private theorem lt_update_iff
    (hstop : ∀ w x y (t : ℕ), (∀ s : Fin n, (s : ℕ) < t → x s = y s) →
      (t < N (w, x) ↔ t < N (w, y))) (w : W) (x : Fin n → ℝ) (t : Fin n) (a : ℝ) :
    (t : ℕ) < N (w, Function.update x t a) ↔ (t : ℕ) < N (w, x) :=
  hstop w _ x t fun s hs ↦ Function.update_of_ne (fun h ↦ by rw [h] at hs; exact lt_irrefl _ hs) _ _

section Theorems

variable {ρ : Measure W} [IsProbabilityMeasure ρ] {ν : Fin n → Measure ℝ}
  [∀ t, IsProbabilityMeasure (ν t)] {μ : ℝ}

-- The weight `1{t < N} / N` of the round `t` is measurable.
private theorem measurable_weight (hNm : Measurable N) (t : Fin n) :
    Measurable fun z : W × (Fin n → ℝ) ↦ if (t : ℕ) < N z then (1 : ℝ) / N z else 0 :=
  Measurable.ite (measurableSet_lt measurable_const hNm)
    (measurable_const.div ((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp hNm))
    measurable_const

omit [MeasurableSpace W] in
-- The weight `1{t < N} / N` of the round `t` lies in `[0, 1]`.
private theorem abs_weight_le (hN1 : ∀ z, 1 ≤ N z) (t : Fin n) (z : W × (Fin n → ℝ)) :
    |if (t : ℕ) < N z then (1 : ℝ) / N z else 0| ≤ 1 := by
  have : (1 : ℝ) ≤ N z := by exact_mod_cast hN1 z
  have h0 : (0 : ℝ) < N z := by linarith
  split_ifs
  · rw [abs_of_pos (div_pos one_pos h0)]; exact div_le_one_of_le₀ this h0.le
  · simp

-- The sample mean is integrable.
private theorem integrable_sampleMean (hint : ∀ t, Integrable id (ν t)) (hNm : Measurable N)
    (hN1 : ∀ z, 1 ≤ N z) : Integrable (sampleMean N) (ρ.prod (Measure.pi ν)) :=
  (integrable_finsetSum _ fun t _ ↦ (integrable_coord ρ ν (hint t)).abs).mono'
    (measurable_sampleMean hNm).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_sampleMean_le (hN1 z))

-- The bias as a sum over the rounds: `E M - μ = ∑_t E[(x_t - μ) 1{t < N} / N]`.
private theorem integral_sampleMean_sub_eq (hint : ∀ t, Integrable id (ν t)) (hNm : Measurable N)
    (hN1 : ∀ z, 1 ≤ N z) (hNn : ∀ z, N z ≤ n) :
    ∫ z, sampleMean N z ∂(ρ.prod (Measure.pi ν)) - μ = ∑ t : Fin n,
      ∫ z, (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) / N z else 0)
        ∂(ρ.prod (Measure.pi ν)) := by
  have hterm : ∀ t : Fin n, Integrable (fun z : W × (Fin n → ℝ) ↦
      (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) / N z else 0)) (ρ.prod (Measure.pi ν)) :=
    fun t ↦ (((integrable_coord ρ ν (hint t)).sub (integrable_const μ)).bdd_mul (c := 1)
      (measurable_weight hNm t).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_weight_le hN1 t z)).congr
      (ae_of_all _ fun z ↦ mul_comm _ _)
  rw [← integral_finsetSum _ fun t _ ↦ hterm t]
  have hsub := integral_sub (integrable_sampleMean (ρ := ρ) hint hNm hN1) (integrable_const μ)
  simp only [integral_const, probReal_univ, one_smul] at hsub
  rw [← hsub]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp only
    rw [sampleMean_sub _ (hN1 z) (hNn z)])

/-- **For independent integrable rewards of the same mean and a number of plays $1 \le N \le n$
given by a stopping rule, the bias of the sample mean is minus its covariance with the number of
plays divided by the mean number of plays, and for square-integrable rewards its absolute value is
at most the product of the standard deviations of the sample mean and of the number of plays,
divided by the mean number of plays.** Let $n \ge 1$ and let $\nu_0, \dots, \nu_{n-1}$ be
probability laws on $\mathbb{R}$ with finite means, all equal to $\mu$. The rewards $x = (x_0,
\dots, x_{n-1})$ of an arm are independent with these laws, and further information $w$, with any
law, is independent of them. The number of plays $N = N(w, x)$ is a measurable function of $(w, x)$
with $1 \le N \le n$ and is a stopping rule: for every $t$, whether $N > t$ depends only on $w$ and
$x_0, \dots, x_{t-1}$. The sample mean is $M = (x_0 + \dots + x_{N-1})/N$, and expectations,
variances and covariances are under the joint law of $w$ and $x$.

1. $\mathbb{E}[N M] = \mu\, \mathbb{E} N$.
2. $\mathbb{E} M - \mu = -\operatorname{Cov}(M, N) / \mathbb{E} N$; so the sample mean is biased
   downward exactly when it is positively correlated with the number of plays.
3. If moreover every $\nu_t$ has a finite second moment, then
   $|\mathbb{E} M - \mu| \le \sigma_M \sigma_N / \mathbb{E} N$, where $\sigma_M$ and $\sigma_N$ are
   the standard deviations of $M$ and $N$.

Source: item 1 is a form of Wald's equation: A. Wald, *On Cumulative Sums of Random Variables*,
Annals of Mathematical Statistics 15, 1944 (not read; unverified). Item 2, with item 1 in the form
$\mathbb{E}[N (M - \mu)] = 0$, is derived for a response-adaptive trial of fixed size with binary
outcomes in J. Bowden and L. Trippa, *Unbiased Estimation for Response Adaptive Clinical Trials*,
Statistical Methods in Medical Research 26(5), 2017, 2376–2388, Section 3, equation (6) (not read;
unverified), and, for identically distributed rewards, it is also J. Shin, A. Ramdas and A. Rinaldo,
*Are sample means in multi-armed bandits positively or negatively biased?*, NeurIPS 2019,
Proposition 5 (not read; unverified). Derived here: item 3 and the statement for laws that may
differ but have the same mean and with the further information $w$, with their proofs. -/
theorem integral_sampleMean_sub (hint : ∀ t, Integrable id (ν t))
    (hmean : ∀ t, ∫ a, a ∂ν t = μ) (hNm : Measurable N) (hN1 : ∀ z, 1 ≤ N z)
    (hNn : ∀ z, N z ≤ n)
    (hstop : ∀ w x y (t : ℕ), (∀ s : Fin n, (s : ℕ) < t → x s = y s) →
      (t < N (w, x) ↔ t < N (w, y))) :
    ∫ z, N z * sampleMean N z ∂(ρ.prod (Measure.pi ν)) =
      μ * ∫ z, (N z : ℝ) ∂(ρ.prod (Measure.pi ν)) ∧
    ∫ z, sampleMean N z ∂(ρ.prod (Measure.pi ν)) - μ =
      -cov[sampleMean N, fun z ↦ (N z : ℝ); ρ.prod (Measure.pi ν)] /
        ∫ z, (N z : ℝ) ∂(ρ.prod (Measure.pi ν)) ∧
    ((∀ t, MemLp id 2 (ν t)) →
      |∫ z, sampleMean N z ∂(ρ.prod (Measure.pi ν)) - μ| ≤
        √Var[sampleMean N; ρ.prod (Measure.pi ν)] *
          √Var[fun z ↦ (N z : ℝ); ρ.prod (Measure.pi ν)] /
            ∫ z, (N z : ℝ) ∂(ρ.prod (Measure.pi ν))) := by
  set P := ρ.prod (Measure.pi ν)
  set M := sampleMean N
  have hNr : Measurable fun z ↦ (N z : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp hNm
  have hNbdd : ∀ z, ‖(N z : ℝ)‖ ≤ n := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hNn z
  have hNint : Integrable (fun z ↦ (N z : ℝ)) P :=
    (integrable_const (n : ℝ)).mono' hNr.aestronglyMeasurable (ae_of_all _ hNbdd)
  have hMint : Integrable M P := integrable_sampleMean hint hNm hN1
  have hNMint : Integrable (fun z ↦ (N z : ℝ) * M z) P :=
    hMint.bdd_mul hNr.aestronglyMeasurable (ae_of_all _ hNbdd)
  have hEN : 1 ≤ ∫ z, (N z : ℝ) ∂P := by
    have h := integral_mono (integrable_const (1 : ℝ)) hNint fun z ↦
      (by exact_mod_cast hN1 z : (1 : ℝ) ≤ N z)
    simpa using h
  -- Wald's identity.
  have hind : ∀ t : Fin n, Measurable fun z : W × (Fin n → ℝ) ↦
      if (t : ℕ) < N z then (1 : ℝ) else 0 := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const hNm) measurable_const measurable_const
  have hindb : ∀ (t : Fin n) (z : W × (Fin n → ℝ)),
      |if (t : ℕ) < N z then (1 : ℝ) else 0| ≤ 1 := fun t z ↦ by split_ifs <;> simp
  have hzero : ∀ t : Fin n, ∫ z, (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) else 0) ∂P = 0 := by
    intro t
    have hconst : ∀ w x a, (if (t : ℕ) < N (w, Function.update x t a) then (1 : ℝ) else 0) =
        if (t : ℕ) < N (w, x) then 1 else 0 := fun w x a ↦ by
      simp only [lt_update_iff hstop]
    have h1 := integral_coord_mul_le' (ρ := ρ) t (hint t) (hmean t) (hind t) (hindb t)
      fun w x a b _ ↦ by simp only [hconst, le_refl]
    have h2 := integral_coord_mul_le' (ρ := ρ) t (hint t) (hmean t) (hind t).neg
      (fun z ↦ by rw [Pi.neg_apply, abs_neg]; exact hindb t z)
      fun w x a b _ ↦ by simp only [Pi.neg_apply, hconst, le_refl]
    simp only [Pi.neg_apply, mul_neg, integral_neg] at h2
    linarith
  have hterm : ∀ t : Fin n, Integrable (fun z : W × (Fin n → ℝ) ↦
      (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) else 0)) P := fun t ↦
    (((integrable_coord ρ ν (hint t)).sub (integrable_const μ)).bdd_mul (c := 1)
      (hind t).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact hindb t z)).congr (ae_of_all _ fun z ↦ mul_comm _ _)
  have hwald : ∫ z, (N z : ℝ) * M z ∂P = μ * ∫ z, (N z : ℝ) ∂P := by
    have h : ∫ z, ((N z : ℝ) * M z - μ * N z) ∂P = 0 := by
      rw [integral_congr_ae (ae_of_all _ fun z ↦ mul_sampleMean_sub μ (hN1 z) (hNn z)),
        integral_finsetSum _ fun t _ ↦ hterm t]
      exact sum_eq_zero fun t _ ↦ hzero t
    rw [integral_sub hNMint (hNint.const_mul μ), integral_const_mul] at h
    linarith
  -- The covariance.
  have hcov : cov[M, fun z ↦ (N z : ℝ); P] =
      ∫ z, (N z : ℝ) * M z ∂P - (∫ z, M z ∂P) * ∫ z, (N z : ℝ) ∂P := by
    rw [covariance]
    set a := ∫ z, M z ∂P
    set b := ∫ z, (N z : ℝ) ∂P
    have e : ∀ z, (M z - a) * ((N z : ℝ) - b) =
        (N z : ℝ) * M z - b * M z - a * N z + a * b := fun z ↦ by ring
    simp only [e]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    · ring
    · exact hNMint
    · exact hMint.const_mul b
    · exact hNMint.sub (hMint.const_mul b)
    · exact hNint.const_mul a
    · exact (hNMint.sub (hMint.const_mul b)).sub (hNint.const_mul a)
    · exact integrable_const _
  have hbias : ∫ z, M z ∂P - μ = -cov[M, fun z ↦ (N z : ℝ); P] / ∫ z, (N z : ℝ) ∂P := by
    rw [hcov, hwald]
    field_simp
    ring
  refine ⟨hwald, hbias, fun hL2 ↦ ?_⟩
  -- The Cauchy–Schwarz bound.
  have hcoord2 : ∀ t : Fin n, MemLp (fun z : W × (Fin n → ℝ) ↦ z.2 t) 2 P := fun t ↦
    (hL2 t).comp_measurePreserving (measurePreserving_coord ρ ν t)
  have hM2 : MemLp M 2 P :=
    (memLp_finsetSum univ (f := fun t (z : W × (Fin n → ℝ)) ↦ |z.2 t|)
      fun t _ ↦ (hcoord2 t).abs).of_le
      (measurable_sampleMean hNm).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (abs_sampleMean_le (hN1 z)).trans (le_abs_self _))
  have hN2 : MemLp (fun z ↦ (N z : ℝ)) 2 P :=
    memLp_of_bounded (a := 0) (b := n) (ae_of_all _ fun z ↦ ⟨Nat.cast_nonneg _,
      by exact_mod_cast hNn z⟩) hNr.aestronglyMeasurable 2
  have hcs := (CDIS.cauchy_schwarz (hM2.sub (memLp_const (∫ z, M z ∂P)))
    (hN2.sub (memLp_const (∫ z, (N z : ℝ) ∂P)))).1.trans
    (CDIS.cauchy_schwarz (hM2.sub (memLp_const (∫ z, M z ∂P)))
      (hN2.sub (memLp_const (∫ z, (N z : ℝ) ∂P)))).2.1
  simp only [Pi.sub_apply] at hcs
  rw [variance_eq_integral (measurable_sampleMean hNm).aemeasurable,
    variance_eq_integral hNr.aemeasurable, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    hbias, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < ∫ z, (N z : ℝ) ∂P)]
  exact div_le_div_of_nonneg_right (by rw [covariance]; exact hcs) (by linarith)

/-- **For independent integrable rewards of the same mean and a number of plays $1 \le N \le n$
given by a stopping rule, the sample mean is at most the true mean in expectation if a better reward
never leads to fewer plays, and at least the true mean if it never leads to more plays.** Let $n \ge
1$ and let $\nu_0, \dots, \nu_{n-1}$ be probability laws on $\mathbb{R}$ with finite means, all
equal to $\mu$. The rewards $x = (x_0, \dots, x_{n-1})$ of an arm are independent with these laws,
and further information $w$, with any law, is independent of them. The number of plays $N = N(w, x)$
is a measurable function of $(w, x)$ with $1 \le N \le n$ and is a stopping rule: for every $t$,
whether $N > t$ depends only on $w$ and $x_0, \dots, x_{t-1}$. The sample mean is $M = (x_0 +
\dots + x_{N-1})/N$, and expectations, variances and covariances are under the joint law of $w$ and
$x$.

1. If $N$ is nondecreasing in each reward $x_t$ separately, $w$ and the other rewards being fixed,
   then $\mathbb{E} M \le \mu$.
2. If $N$ is nonincreasing in each reward $x_t$ separately, $w$ and the other rewards being fixed,
   then $\mathbb{E} M \ge \mu$.

Source: for independent identically distributed rewards and a nonadaptive stopping time, item 1
(optimistic sampling) and item 2 (pessimistic sampling) are J. Shin, A. Ramdas and A. Rinaldo, *Are
sample means in multi-armed bandits positively or negatively biased?*, NeurIPS 2019, Theorem 7 (not
read; unverified); item 1 contains X. Nie, X. Tian, J. Taylor and J. Zou, *Why Adaptively Collected
Data Have Negative Bias and How to Correct for It*, AISTATS 2018, Theorem 1 (not read; unverified),
as a case. Derived here: the statement for laws that may differ but have the same mean and with the
further information $w$, with its proof. -/
theorem integral_sampleMean_sign (hint : ∀ t, Integrable id (ν t))
    (hmean : ∀ t, ∫ a, a ∂ν t = μ) (hNm : Measurable N) (hN1 : ∀ z, 1 ≤ N z)
    (hNn : ∀ z, N z ≤ n)
    (hstop : ∀ w x y (t : ℕ), (∀ s : Fin n, (s : ℕ) < t → x s = y s) →
      (t < N (w, x) ↔ t < N (w, y))) :
    ((∀ w x (t : Fin n), Monotone fun a ↦ N (w, Function.update x t a)) →
      ∫ z, sampleMean N z ∂(ρ.prod (Measure.pi ν)) ≤ μ) ∧
    ((∀ w x (t : Fin n), Antitone fun a ↦ N (w, Function.update x t a)) →
      μ ≤ ∫ z, sampleMean N z ∂(ρ.prod (Measure.pi ν))) := by
  have hsum := integral_sampleMean_sub_eq (ρ := ρ) (μ := μ) hint hNm hN1 hNn
  have hmeas := measurable_weight hNm
  have hbdd := abs_weight_le hN1
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle : ∀ t : Fin n, ∫ z, (z.2 t - μ) * (if (t : ℕ) < N z then (1 : ℝ) / N z else 0)
        ∂(ρ.prod (Measure.pi ν)) ≤ 0 := by
      intro t
      refine integral_coord_mul_le' t (hint t) (hmean t) (hmeas t) (hbdd t) fun w x a b hab ↦ ?_
      simp only [lt_update_iff hstop]
      split_ifs
      · have h1 : (1 : ℝ) ≤ N (w, Function.update x t a) := by exact_mod_cast hN1 _
        exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hmono w x t hab)
      · exact le_rfl
    have := sum_nonpos fun t (_ : t ∈ univ) ↦ hle t
    linarith
  · have hge : ∀ t : Fin n, 0 ≤ ∫ z, (z.2 t - μ) *
        (if (t : ℕ) < N z then (1 : ℝ) / N z else 0) ∂(ρ.prod (Measure.pi ν)) := by
      intro t
      have h := integral_coord_mul_le' (ρ := ρ) t (hint t) (hmean t) (hmeas t).neg
        (fun z ↦ by rw [Pi.neg_apply, abs_neg]; exact hbdd t z) fun w x a b hab ↦ by
          simp only [Pi.neg_apply, lt_update_iff hstop, neg_le_neg_iff]
          split_ifs
          · have h1 : (1 : ℝ) ≤ N (w, Function.update x t b) := by exact_mod_cast hN1 _
            exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hanti w x t hab)
          · exact le_rfl
      simp only [Pi.neg_apply, mul_neg, integral_neg] at h
      linarith
    have := sum_nonneg fun t (_ : t ∈ univ) ↦ hge t
    linarith

end Theorems

/-! ### An example -/

/-- **Number of plays when an arm is played again after a first reward of at least one.** For $z =
(w, x)$ with $w$ in a one-point set and $x = (x_0, x_1) \in \mathbb R^2$, the number of plays is $2$
if $x_0 \ge 1$ and $1$ otherwise.

Source: introduced here. -/
noncomputable def secondIfOne (z : Unit × (Fin 2 → ℝ)) : ℕ := if 1 ≤ z.2 0 then 2 else 1

/-- **An arm with two independent rewards equal to $1$ with probability $p$ and to $0$ otherwise,
played a second time exactly when its first reward is $1$, has a sample mean of mean $p(1 + p)/2$: a
bias of $-p(1 - p)/2$.** Let $0 \le p \le 1$ and let the two rewards $x_0, x_1$ of an arm be
independent, each equal to $1$ with probability $p$ and to $0$ otherwise, so that each has mean $p$.
The arm is played twice if $x_0 \ge 1$ and once otherwise, and $M$ is the mean of its rewards over
its plays. Then $\mathbb{E} M = p(1 + p)/2$, that is $\mathbb{E} M - p = -p(1 - p)/2$.

Source: the bias $-p(1 - p)/2$ is, with $\mu_1 = p$, the case $\mu_2 = 1$ of the bias $-\mu_1(1 -
\mu_1)\mu_2/2$ computed in X. Nie, X. Tian, J. Taylor and J. Zou, *Why Adaptively Collected Data
Have Negative Bias and How to Correct for It*, AISTATS 2018, Section 3 (not read; unverified). -/
theorem integral_sampleMean_bernoulli (p : I) :
    ∫ z, sampleMean secondIfOne z ∂((Measure.dirac ()).prod
      (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 p)) = p * (1 + p) / 2 := by
  set B := bernoulliMeasure (1 : ℝ) 0 p
  -- The sample mean as a function of the two rewards.
  set h : ℝ × ℝ → ℝ := fun q ↦ if 1 ≤ q.1 then (q.1 + q.2) / 2 else q.1
  have hh : ∀ x : Fin 2 → ℝ, sampleMean secondIfOne ((), x) =
      h (MeasurableEquiv.finTwoArrow x) := by
    intro x
    by_cases hx : 1 ≤ x 0 <;>
      simp [sampleMean, secondIfOne, h, Fin.sum_univ_two, MeasurableEquiv.finTwoArrow_apply,
        hx]
  have hmeas : Measurable (sampleMean secondIfOne) := by
    refine measurable_sampleMean ?_
    exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_pi_apply 0).comp measurable_snd)) measurable_const measurable_const
  rw [Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hmeas.aestronglyMeasurable]
  simp only [hh]
  rw [(measurePreserving_finTwoArrow B).integral_comp' h]
  have hint : Integrable h (B.prod B) := by
    have h1 : Integrable (fun q : ℝ × ℝ ↦ |q.1| + |q.2|) (B.prod B) :=
      ((integrable_bernoulliMeasure 1 0 p id).abs.comp_fst B).add
        ((integrable_bernoulliMeasure 1 0 p id).abs.comp_snd B)
    refine h1.mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · exact (Measurable.ite (measurableSet_le measurable_const measurable_fst)
        ((measurable_fst.add measurable_snd).div_const 2) measurable_fst).aestronglyMeasurable
    · simp only [h, Real.norm_eq_abs]
      split_ifs
      · rw [abs_div, abs_two]
        have := abs_add_le q.1 q.2
        have : 0 ≤ |q.1| := abs_nonneg _
        have : 0 ≤ |q.2| := abs_nonneg _
        linarith
      · have : 0 ≤ |q.2| := abs_nonneg _
        linarith
  rw [integral_prod _ hint]
  simp only [B, integral_bernoulliMeasure, h, smul_eq_mul]
  norm_num
  ring

end Cslib.MachineLearning.Bandit.AdaptiveSampleMeanBias
