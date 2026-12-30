/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
public import CSLibExt.MachineLearning.SimpleRegret.Basic
public import MathlibExt.InformationTheory.BinaryTestKLConverse
import MathlibExt.InformationTheory.BinaryRelativeEntropyFundamental
public import MathlibExt.InformationTheory.ScalarGaussianKL
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Rare large losses of a bandit policy

A bandit policy can have an expected loss of order $\log n$ over $n$ rounds. Is one run of it then
safe, or can a run go wrong until the end, and how rare is this? Take two stochastic bandits $\nu$
and $\nu'$ with $k$ arms that differ in the reward law of one arm $a$ only, and a policy $\pi$ on
the canonical bandit model with horizon $n$; the policy does not know which of the two it faces, and
it learns about this only through the rewards of the arm $a$. Let $N$ be the number of rounds in
which the arm $a$ is played, $L = \mathbb E_{\nu'}[N]$ its mean number of plays in $\nu'$, and
$D = \mathrm{KL}(P'_a \,\|\, P_a)$ the relative entropy of the two reward laws of the arm $a$, in
nats, assumed finite. Think of the arm $a$ as bad in $\nu'$ and the best one in $\nu$: a good policy
plays it rarely in $\nu'$, and then, with a probability that the theorems bound from below, it plays
it rarely in $\nu$ too, where every round without it costs at least the gap.

* `meanPullCount`: the mean number of plays of an arm in $n$ rounds.
* `exp_le_measureReal_pullCount_le`: for every $m > L$,
  $\mathbb P_\nu(N \le m) \ge \exp(-(L D + \log 2)/(1 - L/m))$.
* `large_loss`: if every other arm has a mean at least $\Delta \ge 0$ below that of the arm $a$ in
  $\nu$, the loss of a run, that is its cumulative regret, the sum over the rounds of the gap of the
  arm played, is at least $\Delta (n - m)$ with at least the same probability; and for $n \ge 1$,
  $L \le c \log n$ and $4L \le n$, $\mathbb P_\nu(N \le n/2)$ and the probability of a loss of at
  least $\Delta n / 2$ are at least $n^{-2cD}/4$.
* `le_meanPullCount_of_measureReal_le`: for $m > 0$ and $0 < p < 1$, if
  $\mathbb P_\nu(N \le m) \le p$ then $L \ge (\log(1/p) - \log 2)/(D + \log(1/p)/m)$.
* `gaussian_rare_loss`: for Gaussian reward laws of the arm $a$ with variance $v > 0$ and means
  $\mu + \Delta$ in $\nu$ and $\mu - \delta$ in $\nu'$, $D = (\Delta + \delta)^2/(2v)$, and the
  bound of the first theorem holds with this $D$.

**Reading.** In the setting above, let the arm $a$ be the best one in $\nu$, every other arm having
a mean at least $\Delta \ge 0$ below it. For a policy that plays the arm $a$ at most $c \log n$
times in the mean in $\nu'$, for this horizon $n \ge 1$ with $4 c \log n \le n$, a run in $\nu$
plays the best arm $a$ at most $n/2$ times, and so has a loss of at least $\Delta n/2$, linear in
$n$, with probability at least $n^{-2cD}/4$, a power of $n$. Making these runs rarer has a price:
for $n \ge 2$, by the price-of-safety theorem with $p = n^{-3}$ and $m = n/2$, a policy whose runs
in $\nu$ play the arm $a$ at most $n/2$ times with probability at most $n^{-3}$ plays it at least
$(3 \log n - \log 2)/(D + 6 \log(n)/n)$ times in the mean in $\nu'$, which costs when $a$ is not a
best arm there. The theorems compare the probability of a bad run in $\nu$ with the mean number of
plays in $\nu'$; they hold for every policy, whatever it does in other bandits.

**Not claimed:** upper bounds on these probabilities for a given policy; the best exponent; policies
that know the gaps or the horizon.

## References

* J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
  estimates in multi-armed bandits*, Theoretical Computer Science 410 (2009), 1876–1902.
* L. Fan and P. W. Glynn, *The fragility of optimized bandit algorithms*, arXiv preprint, 2021.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section
  14.2 (p. 189) for the relative entropy of two normal laws, and Theorem 14.2 (p. 190).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024: Part I, Exercise I.21(a,b), p. 178.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open Real (log exp exp_le_exp exp_log log_nonneg log_nonpos log_inv log_div binEntropy_le_log_two
  binEntropy_eq_negMulLog_add_negMulLog_one_sub negMulLog)
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Mean number of plays of an arm.** For a stochastic bandit $\nu$ with $k$ arms, a policy $\pi$,
a horizon $n$ and an arm $a$, the mean $\mathbb E_\nu[N]$ of the number $N$ of rounds among the
first $n$ in which $\pi$ plays $a$, under the canonical bandit model.

Source: introduced here. -/
noncomputable def meanPullCount (ν : StochasticBandit k) (π : Policy k) (n : ℕ) (a : Fin k) : ℝ :=
  ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν π n

/-! ### Two steps -/

-- The relative entropy of the two canonical laws when the bandits differ in the arm `a` only.
private theorem klDiv_canonicalLaw_eq_mul (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ)
    (a : Fin k) (hdiff : ∀ j, j ≠ a → ν.law j = ν'.law j) :
    klDiv (canonicalLaw ν' π n) (canonicalLaw ν π n) =
      ENNReal.ofReal (meanPullCount ν' π n a) * klDiv (ν'.law a) (ν.law a) := by
  obtain ⟨h1, h2⟩ := klDiv_canonicalLaw_eq_sum ν' ν π n
  rw [h1, sum_eq_single a (fun j _ hj ↦ by rw [hdiff j hj, klDiv_self, mul_zero])
    (fun h ↦ absurd (mem_univ a) h), h2 a]
  congr 1
  have hint := integrable_pullCount (canonicalLaw ν' π n) a
  rw [meanPullCount, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun h ↦ Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]

/-! ### Few plays of the best arm -/

/-- **For two bandits that differ in the arm $a$ only, $D = \mathrm{KL}(P'_a \,\|\, P_a) < \infty$,
$L$ the mean number of plays of $a$ in $\nu'$ and every $m > L$, the probability in $\nu$ that $a$
is played at most $m$ times is at least $\exp(-(L D + \log 2)/(1 - L/m))$.** Let $k$ be a number of
arms, $n$ a horizon and $\pi$ a policy, and let $\nu = (P_1, \dots, P_k)$ and
$\nu' = (P'_1, \dots, P'_k)$ be two stochastic bandits with $P_j = P'_j$ for every arm $j \ne a$; on
the canonical bandit model, $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ are the laws of the history of
$n$ rounds of $\pi$ with $\nu$ and with $\nu'$. The policy does not know which of the two bandits it
faces; it learns about this only through the rewards of the arm $a$. Let $N$ be the number of rounds
in which the arm $a$ is played, $L = \mathbb E_{\nu'}[N]$ its mean in $\nu'$, and
$D = \mathrm{KL}(P'_a \,\|\, P_a)$, in nats, assumed finite. Then for every real $m > L$,

$$\mathbb P_\nu(N \le m) \ge \exp\Bigl(-\frac{L D + \log 2}{1 - L/m}\Bigr).$$

Source: derived here, except that for $L = 0$ the bound $1/2$ also follows from the
Bretagnolle–Huber inequality for the event $N > m$, which has probability $0$ in $\nu'$: T.
Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorem 14.2
(p. 190). That a bandit policy with a logarithmic expected regret can have a large regret with a
probability that decreases only polynomially in the number of rounds is the subject of J.-Y.
Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance estimates
in multi-armed bandits*, Theoretical Computer Science 410 (2009), 1876–1902, and of L. Fan and P. W.
Glynn, *The fragility of optimized bandit algorithms*, arXiv preprint, 2021. -/
theorem exp_le_measureReal_pullCount_le (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ)
    (a : Fin k) (hdiff : ∀ j, j ≠ a → ν.law j = ν'.law j) (hD : klDiv (ν'.law a) (ν.law a) ≠ ∞)
    {m : ℝ} (hm : meanPullCount ν' π n a < m) :
    exp (-((meanPullCount ν' π n a * (klDiv (ν'.law a) (ν.law a)).toReal + log 2) /
        (1 - meanPullCount ν' π n a / m))) ≤
      (canonicalLaw ν π n).real {h | (pullCount a h : ℝ) ≤ m} := by
  set L := meanPullCount ν' π n a with hL
  set D := (klDiv (ν'.law a) (ν.law a)).toReal with hDdef
  set A : Set (History k n) := {h | (pullCount a h : ℝ) ≤ m} with hA
  have hL0 : 0 ≤ L := integral_nonneg fun h ↦ Nat.cast_nonneg _
  have hLint : L = ∫ h, (pullCount a h : ℝ) ∂canonicalLaw ν' π n := rfl
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hm0 : 0 < m := hL0.trans_lt hm
  have hAmeas : MeasurableSet A :=
    measurableSet_le (measurable_from_nat.comp (measurable_pullCount a)) measurable_const
  -- the probability of `A` under `ν'` is at least `1 - L / m` (Markov's inequality)
  have hmarkov : 1 - L / m ≤ (canonicalLaw ν' π n).real A := by
    have hM := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun h ↦ (Nat.cast_nonneg (pullCount a h) : (0 : ℝ) ≤ _))
      (integrable_pullCount (canonicalLaw ν' π n) a) m
    have hsub : Aᶜ ⊆ {h | m ≤ (pullCount a h : ℝ)} := by
      intro h hh
      simp only [hA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh
      exact hh.le
    have hc : (canonicalLaw ν' π n).real Aᶜ ≤ L / m := by
      rw [le_div_iff₀ hm0, mul_comm]
      rw [hLint]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hm0.le).trans hM
    rw [probReal_compl_eq_one_sub hAmeas] at hc
    linarith
  have ha0 : 0 < 1 - L / m := by rw [sub_pos, div_lt_one hm0]; exact hm
  -- the relative entropy of the two canonical laws is `L D`
  have hkl := klDiv_canonicalLaw_eq_mul ν ν' π n a hdiff
  rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul hL0] at hkl
  set q := (canonicalLaw ν π n).real A with hb
  -- the probability of `A` under `ν` is positive: the law under `ν'` is absolutely continuous with
  -- respect to the law under `ν`, and it gives `A` a positive probability
  have hbpos : 0 < q := by
    rcases (measureReal_nonneg : 0 ≤ q).eq_or_lt with h0 | h0
    · exfalso
      have hac : canonicalLaw ν' π n ≪ canonicalLaw ν π n := by
        by_contra hnac
        rw [klDiv_of_not_ac hnac] at hkl
        exact ENNReal.ofReal_ne_top hkl.symm
      have hQ0 : canonicalLaw ν π n A = 0 := (measureReal_eq_zero_iff).1 h0.symm
      have hP0 : (canonicalLaw ν' π n).real A = 0 := by
        rw [measureReal_def, hac hQ0, ENNReal.toReal_zero]
      linarith
    · exact h0
  have hlog := (MathlibExt.InformationTheory.measureReal_mul_log_inv_le_klDiv_add_log_two
    (canonicalLaw ν' π n) (canonicalLaw ν π n) hAmeas hbpos).1
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [hkl, ← ENNReal.ofReal_add (mul_nonneg hL0 hD0) hlog2,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hL0 hD0) hlog2), ← hb] at hlog
  -- conclude
  have hX : 0 ≤ L * D + log 2 := add_nonneg (mul_nonneg hL0 hD0) (log_nonneg (by norm_num))
  have hlogb : log (1 / q) ≤ (L * D + log 2) / (1 - L / m) := by
    have h1 : (canonicalLaw ν' π n).real A * log (1 / q) ≤ L * D + log 2 := by linarith
    have hlb : 0 ≤ log (1 / q) := by
      rw [one_div, log_inv, neg_nonneg]
      exact log_nonpos hbpos.le measureReal_le_one
    rw [le_div_iff₀ ha0]
    nlinarith
  rw [one_div, log_inv] at hlogb
  calc exp (-((L * D + log 2) / (1 - L / m))) ≤ exp (log q) := exp_le_exp.2 (by linarith)
    _ = q := exp_log hbpos

/-! ### A large loss -/

-- With few plays of the arm `a`, which is the best arm by a gap `Δ`, the cumulative regret of the
-- history is at least `Δ (n - m)`.
private theorem subset_loss [NeZero k] (ν : StochasticBandit k) (n : ℕ) (a : Fin k) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hgap : ∀ j, j ≠ a → ν.mean j + Δ ≤ ν.mean a) (m : ℝ) :
    {h : History k n | (pullCount a h : ℝ) ≤ m} ⊆
      {h | Δ * (n - m) ≤ SimpleRegret.cumulativeRegret ν h} := by
  intro h hh
  simp only [Set.mem_ofPred_eq] at hh ⊢
  rw [SimpleRegret.cumulativeRegret,
    sum_comp_fst_eq_sum_pullCount_mul (fun j ↦ ν.maxMean - ν.mean j) h,
    sum_congr rfl fun j _ ↦ mul_comm (pullCount j h : ℝ) _]
  have hmax : ν.maxMean = ν.mean a := by
    refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) (ν.mean_le_maxMean a)
    by_cases hj : j = a
    · rw [hj]
    · linarith [hgap j hj]
  have hterm : ∀ j, Δ * (pullCount j h : ℝ) - (if j = a then Δ * (pullCount j h : ℝ) else 0) ≤
      (ν.maxMean - ν.mean j) * (pullCount j h : ℝ) := by
    intro j
    by_cases hj : j = a
    · subst hj; simp [hmax]
    · simp only [hj, ite_false, sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [hgap j hj]) (Nat.cast_nonneg _)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) ↦ hterm j
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq' univ a] at hsum
  simp only [mem_univ, ite_true] at hsum
  have hn : ∑ j, (pullCount j h : ℝ) = n := by exact_mod_cast sum_pullCount h
  rw [hn] at hsum
  nlinarith

/-- **For two bandits that differ in the arm $a$ only, with $D < \infty$, if every other arm has in
$\nu$ a mean at least $\Delta \ge 0$ below that of $a$, then for $m > L$ the loss of a run in $\nu$
is at least $\Delta(n - m)$ with probability at least $\exp(-(L D + \log 2)/(1 - L/m))$; and for
$n \ge 1$, $L \le c \log n$ and $4L \le n$, the probabilities of at most $n/2$ plays of $a$ and of a
loss of at least $\Delta n/2$ are at least $n^{-2cD}/4$.** Let $k$ be a number of arms, $n$ a
horizon and $\pi$ a policy, and let $\nu = (P_1, \dots, P_k)$ and $\nu' = (P'_1, \dots, P'_k)$ be
two stochastic bandits with $P_j = P'_j$ for every arm $j \ne a$; on the canonical bandit model,
$\mathbb P_\nu$ and $\mathbb P_{\nu'}$ are the laws of the history of $n$ rounds of $\pi$ with $\nu$
and with $\nu'$. The policy does not know which of the two bandits it faces; it learns about this
only through the rewards of the arm $a$. Let $N$ be the number of rounds in which the arm $a$ is
played, $L = \mathbb E_{\nu'}[N]$ its mean in $\nu'$, and $D = \mathrm{KL}(P'_a \,\|\, P_a)$, in
nats, assumed finite. Suppose that $\mu_j + \Delta \le \mu_a$ for every $j \ne a$, where
$\Delta \ge 0$ and $\mu_j = \int x \, dP_j(x)$ is the mean of $P_j$, read as $0$ when $P_j$ has no
finite first moment; then $a$ has the largest mean $\mu^*$ of $\nu$. The loss of a run is its
cumulative regret, the sum over the rounds of $\mu^* - \mu_j$ for the arm $j$ played. It is a random
quantity; when every reward law has a finite first moment, its expectation is the regret. Then:

1. for every real $m > L$, the loss of a run in $\nu$ is at least $\Delta(n - m)$ with probability
   at least $\exp(-(L D + \log 2)/(1 - L/m))$;
2. for every real $c$, if $n \ge 1$, $L \le c \log n$ and $4L \le n$, then
   $\mathbb P_\nu(N \le n/2) \ge n^{-2cD}/4$ and
   the loss of a run in $\nu$ is at least $\Delta n/2$ with probability at least $n^{-2cD}/4$.

Source: derived here. That a bandit policy with a logarithmic expected regret can have a large
regret with a probability that decreases only polynomially in the number of rounds is the subject of
J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
estimates in multi-armed bandits*, Theoretical Computer Science 410 (2009), 1876–1902, and of L. Fan
and P. W. Glynn, *The fragility of optimized bandit algorithms*, arXiv preprint, 2021. -/
theorem large_loss [NeZero k] (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ) (a : Fin k)
    (hdiff : ∀ j, j ≠ a → ν.law j = ν'.law j) (hD : klDiv (ν'.law a) (ν.law a) ≠ ∞) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hgap : ∀ j, j ≠ a → ν.mean j + Δ ≤ ν.mean a) :
    (∀ m, meanPullCount ν' π n a < m →
      exp (-((meanPullCount ν' π n a * (klDiv (ν'.law a) (ν.law a)).toReal + log 2) /
          (1 - meanPullCount ν' π n a / m))) ≤
        (canonicalLaw ν π n).real
          {h | Δ * (n - m) ≤ SimpleRegret.cumulativeRegret ν h}) ∧
    ∀ c : ℝ, 1 ≤ n → meanPullCount ν' π n a ≤ c * log n → 4 * meanPullCount ν' π n a ≤ n →
      (n : ℝ) ^ (-2 * c * (klDiv (ν'.law a) (ν.law a)).toReal) / 4 ≤
          (canonicalLaw ν π n).real {h | (pullCount a h : ℝ) ≤ n / 2} ∧
        (n : ℝ) ^ (-2 * c * (klDiv (ν'.law a) (ν.law a)).toReal) / 4 ≤
          (canonicalLaw ν π n).real
            {h | Δ * n / 2 ≤ SimpleRegret.cumulativeRegret ν h} := by
  set L := meanPullCount ν' π n a with hL
  set D := (klDiv (ν'.law a) (ν.law a)).toReal with hDdef
  have hL0 : 0 ≤ L := integral_nonneg fun h ↦ Nat.cast_nonneg _
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨fun m hm ↦ ?_, fun c hn hcL h4 ↦ ?_⟩
  · exact (exp_le_measureReal_pullCount_le ν ν' π n a hdiff hD hm).trans
      (measureReal_mono (subset_loss ν n a hΔ hgap m))
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : L < n / 2 := by linarith
    have h1 := exp_le_measureReal_pullCount_le ν ν' π n a hdiff hD hm
    -- the bound of item 1 at `m = n / 2` is at least `n ^ (-2 c D) / 4`
    have hkey : (n : ℝ) ^ (-2 * c * D) / 4 ≤ exp (-((L * D + log 2) / (1 - L / (n / 2)))) := by
      have hden : 1 / 2 ≤ 1 - L / (n / 2) := by
        rw [div_div_eq_mul_div]
        have : L * 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
        linarith
      have hX : 0 ≤ L * D + log 2 := add_nonneg (mul_nonneg hL0 hD0) (log_nonneg (by norm_num))
      have hq : (L * D + log 2) / (1 - L / (n / 2)) ≤ 2 * (L * D + log 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hLD : L * D ≤ c * D * log n := by
        have := mul_le_mul_of_nonneg_right hcL hD0
        linarith
      have hpow : (n : ℝ) ^ (-2 * c * D) = exp (-2 * (c * D * log n)) := by
        rw [Real.rpow_def_of_pos hn0]; ring_nf
      have h4' : exp (-2 * (L * D + log 2)) = exp (-2 * (L * D)) / 4 := by
        rw [show -2 * (L * D + log 2) = -2 * (L * D) + -(2 * log 2) by ring, Real.exp_add,
          show 2 * log 2 = log 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
          Real.exp_neg, exp_log (by norm_num)]
        ring
      calc (n : ℝ) ^ (-2 * c * D) / 4 = exp (-2 * (c * D * log n)) / 4 := by rw [hpow]
        _ ≤ exp (-2 * (L * D)) / 4 :=
          div_le_div_of_nonneg_right (exp_le_exp.2 (by linarith)) (by norm_num)
        _ = exp (-2 * (L * D + log 2)) := h4'.symm
        _ ≤ exp (-((L * D + log 2) / (1 - L / (n / 2)))) := exp_le_exp.2 (by linarith)
    refine ⟨hkey.trans h1, hkey.trans (h1.trans (measureReal_mono ?_))⟩
    intro h hh
    have := subset_loss ν n a hΔ hgap ((n : ℝ) / 2) hh
    simp only [Set.mem_ofPred_eq] at this ⊢
    linarith

/-! ### The price of safety -/

/-- **For two bandits that differ in the arm $a$ only, with $D < \infty$, $m > 0$ and $0 < p < 1$:
if the probability in $\nu$ that $a$ is played at most $m$ times is at most $p$, then the mean
number $L$ of plays of $a$ in $\nu'$ is at least $(\log(1/p) - \log 2)/(D + \log(1/p)/m)$.** Let $k$
be a number of arms, $n$ a horizon and $\pi$ a policy, and let $\nu = (P_1, \dots, P_k)$ and
$\nu' = (P'_1, \dots, P'_k)$ be two stochastic bandits with $P_j = P'_j$ for every arm $j \ne a$; on
the canonical bandit model, $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ are the laws of the history of
$n$ rounds of $\pi$ with $\nu$ and with $\nu'$. The policy does not know which of the two bandits it
faces; it learns about this only through the rewards of the arm $a$. Let $N$ be the number of rounds
in which the arm $a$ is played, $L = \mathbb E_{\nu'}[N]$ its mean in $\nu'$, and
$D = \mathrm{KL}(P'_a \,\|\, P_a)$, in nats, assumed finite. Then for every real $m > 0$ and
$0 < p < 1$ with $\mathbb P_\nu(N \le m) \le p$,

$$L \ge \frac{\log(1/p) - \log 2}{D + \log(1/p)/m}.$$

The bound holds whether $L < m$ or $L \ge m$. It compares the probability of a run in $\nu$ with few
plays of $a$ with the mean number of plays of $a$ in $\nu'$.

Source: derived here. -/
theorem le_meanPullCount_of_measureReal_le (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ)
    (a : Fin k) (hdiff : ∀ j, j ≠ a → ν.law j = ν'.law j) (hD : klDiv (ν'.law a) (ν.law a) ≠ ∞)
    {m p : ℝ} (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1)
    (hP : (canonicalLaw ν π n).real {h | (pullCount a h : ℝ) ≤ m} ≤ p) :
    (log (1 / p) - log 2) / ((klDiv (ν'.law a) (ν.law a)).toReal + log (1 / p) / m) ≤
      meanPullCount ν' π n a := by
  set L := meanPullCount ν' π n a with hL
  set D := (klDiv (ν'.law a) (ν.law a)).toReal with hDdef
  have hL0 : 0 ≤ L := integral_nonneg fun h ↦ Nat.cast_nonneg _
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hlp : 0 < log (1 / p) := by
    rw [one_div, log_inv, neg_pos]; exact Real.log_neg hp0 hp1
  have hden : 0 < D + log (1 / p) / m := by positivity
  rw [div_le_iff₀ hden]
  rcases lt_or_ge L m with hLm | hLm
  · have h1 := (exp_le_measureReal_pullCount_le ν ν' π n a hdiff hD hLm).trans hP
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have ha : 0 < 1 - L / m := by rw [sub_pos, div_lt_one hm]; exact hLm
    have h3 : log (1 / p) ≤ (L * D + log 2) / (1 - L / m) := by
      rw [one_div, log_inv]; linarith
    rw [le_div_iff₀ ha] at h3
    have h4 : log (1 / p) * (1 - L / m) = log (1 / p) - L * (log (1 / p) / m) := by
      field_simp
    nlinarith
  · have h1 : log (1 / p) ≤ L * (log (1 / p) / m) := by
      rw [mul_div_assoc', le_div_iff₀ hm]
      nlinarith
    nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 2), mul_nonneg hL0 hD0]

/-! ### Gaussian rewards -/

/-- **For two bandits that differ in the arm $a$ only, with Gaussian reward laws of $a$ of variance
$v > 0$ and means $\mu + \Delta$ in $\nu$ and $\mu - \delta$ in $\nu'$,
$D = (\Delta + \delta)^2/(2v)$, and for every $m > L$ the probability in $\nu$ that $a$ is played at
most $m$ times is at least $\exp(-(L (\Delta + \delta)^2/(2v) + \log 2)/(1 - L/m))$.** Let $k$ be a
number of arms, $n$ a horizon and $\pi$ a policy, and let $\nu$ and $\nu'$ be two stochastic bandits
with the same reward law for every arm $j \ne a$, and with $P_a = \mathcal N(\mu + \Delta, v)$ and
$P'_a = \mathcal N(\mu - \delta, v)$, $v > 0$. Let $N$ be the number of rounds among the first $n$
in which the arm $a$ is played, under the canonical bandit model, and $L = \mathbb E_{\nu'}[N]$.
Then:

1. $\mathrm{KL}(P'_a \,\|\, P_a) = (\Delta + \delta)^2/(2v)$;
2. for every real $m > L$,
   $\mathbb P_\nu(N \le m) \ge \exp(-(L (\Delta + \delta)^2/(2v) + \log 2)/(1 - L/m))$.

Source: item 1 is the relative entropy of two normal laws with the same variance: T. Lattimore and
Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section 14.2, p. 189; for
$v = 1$ and $\mu + \Delta = 0$ it is also the equality case in Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise I.21(a,b), p. 178.
Derived here: item 2, with its proof. -/
theorem gaussian_rare_loss (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ) (a : Fin k)
    (hdiff : ∀ j, j ≠ a → ν.law j = ν'.law j) {μ Δ δ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hν : ν.law a = gaussianReal (μ + Δ) v) (hν' : ν'.law a = gaussianReal (μ - δ) v) {m : ℝ}
    (hm : meanPullCount ν' π n a < m) :
    klDiv (ν'.law a) (ν.law a) = ENNReal.ofReal ((Δ + δ) ^ 2 / (2 * v)) ∧
      exp (-((meanPullCount ν' π n a * ((Δ + δ) ^ 2 / (2 * v)) + log 2) /
          (1 - meanPullCount ν' π n a / m))) ≤
        (canonicalLaw ν π n).real {h | (pullCount a h : ℝ) ≤ m} := by
  have hKL : klDiv (ν'.law a) (ν.law a) = ENNReal.ofReal ((Δ + δ) ^ 2 / (2 * v)) := by
    rw [hν, hν',
      MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ v hv]
    congr 1
    ring
  refine ⟨hKL, ?_⟩
  have h := exp_le_measureReal_pullCount_le ν ν' π n a hdiff (by rw [hKL]; exact
    ENNReal.ofReal_ne_top) hm
  rwa [hKL, ENNReal.toReal_ofReal (by positivity)] at h

end Cslib.MachineLearning.Bandit
